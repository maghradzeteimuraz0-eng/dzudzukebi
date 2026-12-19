package com.ghastbot.client;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Random;
import java.util.Set;
import java.util.function.Predicate;

import net.fabricmc.api.ClientModInitializer;
import net.fabricmc.api.EnvType;
import net.fabricmc.api.Environment;
import net.fabricmc.fabric.api.client.event.lifecycle.v1.ClientTickEvents;
import net.fabricmc.fabric.api.client.keybinding.v1.KeyBindingHelper;
import net.minecraft.block.BlockState;
import net.minecraft.block.Blocks;
import net.minecraft.client.MinecraftClient;
import net.minecraft.client.gui.screen.Screen;
import net.minecraft.client.gui.screen.ingame.HandledScreen;
import net.minecraft.client.network.ClientPlayerEntity;
import net.minecraft.client.option.KeyBinding;
import net.minecraft.client.util.InputUtil;
import net.minecraft.client.world.ClientWorld;
import net.minecraft.entity.Entity;
import net.minecraft.entity.EntityType;
import net.minecraft.entity.ItemEntity;
import net.minecraft.entity.player.PlayerAbilities;
import net.minecraft.entity.player.PlayerInventory;
import net.minecraft.item.BlockItem;
import net.minecraft.item.Item;
import net.minecraft.item.ItemStack;
import net.minecraft.item.Items;
import net.minecraft.registry.tag.ItemTags;
import net.minecraft.screen.ScreenHandler;
import net.minecraft.screen.slot.Slot;
import net.minecraft.screen.slot.SlotActionType;
import net.minecraft.text.Text;
import net.minecraft.util.Hand;
import net.minecraft.util.Identifier;
import net.minecraft.util.hit.BlockHitResult;
import net.minecraft.util.hit.HitResult;
import net.minecraft.util.math.BlockPos;
import net.minecraft.util.math.Box;
import net.minecraft.util.math.Direction;
import net.minecraft.util.math.MathHelper;
import net.minecraft.util.math.Vec3d;
import net.minecraft.world.BlockView;
import net.minecraft.world.RaycastContext;
import net.minecraft.world.chunk.Chunk;
import net.minecraft.world.chunk.ChunkSection;
import net.minecraft.world.chunk.ChunkStatus;
import org.lwjgl.glfw.GLFW;

/**
 * Ghast Bot 2.0
 *
 * What changed compared to 1.2.0:
 *  - Ghasts are searched up to 100 blocks away (was 64).
 *  - Magma blocks are tracked up to 100 blocks away with an incremental, chunk based scan (was 20).
 *  - Magma is placed like a player does it: against a real neighbouring block, through a real raycast.
 *    No air placing. If a hole has no block next to it, the bot first builds a small support chain of
 *    cheap blocks that is anchored to an existing block, then places the magma on top of that.
 *  - "Human like" behaviour: eased mouse-like rotation (quantised to your mouse sensitivity steps),
 *    aim point jitter, smooth acceleration, random reaction delays, random click pacing, random
 *    eat threshold, attacks only when the crosshair really is on the target.
 */
@Environment(EnvType.CLIENT)
public class GhastBotClient implements ClientModInitializer {

    // ------------------------------------------------------------------ config
    private static final String COMMAND = "ec";

    private static final double SEARCH_RANGE = 100.0;      // ghast search radius
    private static final int MAGMA_RANGE = 100;            // magma tracking radius (blocks, horizontal)
    private static final int MAGMA_Y_RANGE = 64;           // magma tracking radius (blocks, vertical)
    private static final int SCAN_CHUNKS_PER_TICK = 24;
    private static final int SCAN_PAUSE_TICKS = 60;

    private static final double DROP_RADIUS = 16.0;
    private static final double FIREBALL_RANGE = 8.0;
    private static final double DROP_HOVER = 1.4;
    private static final double ATTACK_REACH = 3.0;
    private static final double PLACE_REACH = 4.0;          // vanilla allows 4.5, stay below it
    private static final double PLACE_APPROACH = 3.2;
    private static final double EYE_HEIGHT = 1.62;

    private static final int ATTACK_TIMEOUT = 2400;
    private static final int REPAIR_TIMEOUT = 1500;
    private static final int COLLECT_TIMEOUT = 120;
    private static final int MENU_TIMEOUT = 80;
    private static final int STUCK_TICKS = 40;
    private static final int IGNORE_TICKS = 600;
    private static final int HOLE_BLACKLIST_TICKS = 1200;
    private static final int MAX_SUPPORT_BLOCKS = 4;

    // path finder
    private static final double VERT_COST = 10.0;
    private static final double DIAG_COST = 1.4142;
    private static final int MAX_NODES = 40000;
    private static final int PLAN_RADIUS_H = 130;
    private static final int PLAN_RADIUS_V = 90;
    private static final double GHAST_GOAL_RADIUS = 1.8;
    private static final double FAR_DISTANCE = 8.0;

    /** Items used for support blocks, best first. */
    private static final List<Item> SCAFFOLD_ITEMS = List.of(
            Items.NETHERRACK, Items.COBBLESTONE, Items.COBBLED_DEEPSLATE, Items.BLACKSTONE,
            Items.STONE, Items.DEEPSLATE, Items.DIRT, Items.ANDESITE, Items.DIORITE, Items.GRANITE, Items.TUFF);

    // ------------------------------------------------------------------ state
    private enum State { IDLE, ATTACK, COLLECT, OPEN_CHEST, DEPOSIT, EAT, REPAIR }

    private KeyBinding toggleKey;
    private boolean enabled = false;
    private final Random rng = new Random();

    private State state = State.IDLE;
    private int stateTicks = 0;
    private int cooldown = 0;
    private int clickDelay = 0;
    private boolean finishing = false;
    private int fireballCooldown = 0;
    private Entity target = null;
    private Vec3d lastKillPos = Vec3d.ZERO;
    private final Deque<Integer> queue = new ArrayDeque<>();

    // eating
    private int eatCooldown = 0;
    private float eatHealth = 8.0f;
    private State resumeState = State.IDLE;
    private int resumeTicks = 0;
    private int eatStartCount = -1;
    private boolean eatSawUsing = false;
    private boolean useHeld = false;

    // path following
    private final List<Vec3d> path = new ArrayList<>();
    private int pathIdx = 0;
    private int replanTimer = 0;
    private boolean planFound = false;
    private int stuckTicks = 0;
    private Vec3d stuckPos = Vec3d.ZERO;
    private final Map<Entity, Integer> ignored = new HashMap<>();

    // magma tracking / repair
    private final Set<Long> magmaSeen = new HashSet<>();
    private final Map<Long, Integer> holeBlacklist = new HashMap<>();
    private List<int[]> scanChunks = new ArrayList<>();
    private int scanIdx = 0;
    private int scanPause = 0;
    private long repairTarget = Long.MIN_VALUE;
    private List<BlockPos> repairChain = new ArrayList<>();
    private int repairStep = 0;
    private int repairFails = 0;      // clicks that did not produce a block
    private int aimFails = 0;         // times no reachable face / ray mismatch
    private int placeWait = 0;
    private int supportPlaced = 0;
    private double faceJitterA = 0, faceJitterB = 0;
    private boolean warnedNoMagma = false;
    private boolean warnedNoScaffold = false;
    private int holeCheckTimer = 0;

    // human like behaviour
    private double turnSpeed = 14.0;          // degrees per tick, re-rolled now and then
    private int turnSpeedTimer = 0;
    private double speedJitter = 1.0;
    private Vec3d aimJitter = Vec3d.ZERO;
    private int aimJitterTimer = 0;
    private float attackThreshold = 1.0f;
    private int attackWait = 0;
    private int reactionWait = 0;
    private int idleLookTimer = 0;
    private Vec3d idleLookPoint = null;

    // ------------------------------------------------------------------ init
    @Override
    public void onInitializeClient() {
        KeyBinding.Category category = KeyBinding.Category.create(Identifier.of("ghastbot", "main"));
        toggleKey = KeyBindingHelper.registerKeyBinding(
                new KeyBinding("key.ghastbot.toggle", InputUtil.Type.KEYSYM, GLFW.GLFW_KEY_G, category));
        ClientTickEvents.END_CLIENT_TICK.register(this::onTick);
    }

    private void onTick(MinecraftClient mc) {
        while (toggleKey.wasPressed()) {
            enabled = !enabled;
            resetState();
            say(mc, enabled ? "ON" : "OFF");
        }
        if (!enabled) return;

        ClientPlayerEntity p = mc.player;
        if (p == null || mc.world == null || mc.interactionManager == null) {
            enabled = false;
            resetState();
            return;
        }

        float health = p.getHealth() + p.getAbsorptionAmount();

        if (p.isInLava()) {
            p.setVelocity(0.0, 0.6, 0.0);
            stop(mc, "you are in lava!");
            return;
        }
        if (!p.getAbilities().allowFlying) {
            stop(mc, "you can no longer fly.");
            return;
        }

        boolean inMenuState = state == State.OPEN_CHEST || state == State.DEPOSIT;
        if (mc.currentScreen != null && !inMenuState) {
            setUse(mc, false);
            return;
        }

        stateTicks++;
        if (fireballCooldown > 0) fireballCooldown--;
        if (eatCooldown > 0) eatCooldown--;
        if (attackWait > 0) attackWait--;
        if (placeWait > 0) placeWait--;
        humanTick();
        tickIgnored();
        tickBlacklist();

        if (!inMenuState) {
            scanMagmaStep(mc.world, p);
        }

        if (state != State.EAT && !inMenuState && health <= eatHealth && eatCooldown <= 0) {
            if (!beginEat(mc, p)) {
                stop(mc, "health is low and there is no golden apple in your inventory.");
                return;
            }
        }

        if (state != State.IDLE && !p.isOnGround() && !p.getAbilities().flying) {
            p.getAbilities().flying = true;
            p.sendAbilitiesUpdate();
        }

        switch (state) {
            case IDLE -> tickIdle(mc, p);
            case ATTACK -> tickAttack(mc, p);
            case COLLECT -> tickCollect(mc, p);
            case OPEN_CHEST -> tickOpenChest(mc, p);
            case DEPOSIT -> tickDeposit(mc, p);
            case EAT -> tickEat(mc, p);
            case REPAIR -> tickRepair(mc, p);
        }
    }

    // ------------------------------------------------------------------ human like helpers
    private void humanTick() {
        if (--turnSpeedTimer <= 0) {
            turnSpeedTimer = 20 + rng.nextInt(40);
            turnSpeed = 9.0 + rng.nextDouble() * 15.0;
        }
        speedJitter = MathHelper.clamp(speedJitter + rng.nextGaussian() * 0.012, 0.9, 1.06);
        if (--aimJitterTimer <= 0) {
            aimJitterTimer = 8 + rng.nextInt(18);
            aimJitter = new Vec3d(rng.nextGaussian(), rng.nextGaussian(), rng.nextGaussian());
        }
    }

    /** Random wait, with a small chance of a longer "hesitation". */
    private int humanDelay(int min, int max) {
        int d = min + rng.nextInt(Math.max(1, max - min + 1));
        if (rng.nextInt(20) == 0) d += 4 + rng.nextInt(8);
        return d;
    }

    /**
     * Turns the camera towards a point the way a mouse would: eased steps, small noise, quantised to the
     * increments your mouse sensitivity setting really produces. Returns the remaining angle error in degrees.
     */
    private double aimAt(MinecraftClient mc, ClientPlayerEntity p, Vec3d point) {
        Vec3d d = point.subtract(p.getEyePos());
        double h = Math.sqrt(d.x * d.x + d.z * d.z);
        float targetYaw = (float) Math.toDegrees(Math.atan2(-d.x, d.z));
        float targetPitch = (float) -Math.toDegrees(Math.atan2(d.y, h));
        float dy = MathHelper.wrapDegrees(targetYaw - p.getYaw());
        float dp = targetPitch - p.getPitch();
        double dist = Math.hypot(dy, dp);
        if (dist < 0.05) return dist;

        double step = Math.min(dist, MathHelper.clamp(dist * 0.30, Math.min(dist, 0.9), turnSpeed));
        double sy = dy * step / dist + rng.nextGaussian() * 0.05;
        double sp = dp * step / dist + rng.nextGaussian() * 0.05;

        double sens = mc.options.getMouseSensitivity().getValue() * 0.6 + 0.2;
        double mouseScale = sens * sens * sens * 8.0;          // what the vanilla mouse handler uses
        double degPerPixel = mouseScale * 0.15;
        double px = Math.round(sy / degPerPixel);
        double py = Math.round(sp / degPerPixel);
        if (px != 0 || py != 0) {
            p.changeLookDirection(px * mouseScale, py * mouseScale);
        }

        float ey = MathHelper.wrapDegrees(targetYaw - p.getYaw());
        float ep = targetPitch - p.getPitch();
        return Math.hypot(ey, ep);
    }

    private Vec3d jitteredCenter(Box box) {
        Vec3d c = box.getCenter();
        return c.add(aimJitter.x * box.getLengthX() * 0.12,
                aimJitter.y * box.getLengthY() * 0.12,
                aimJitter.z * box.getLengthZ() * 0.12);
    }

    /** Smooth acceleration instead of snapping the velocity. */
    private void steer(ClientPlayerEntity p, Vec3d toward, double speed) {
        PlayerAbilities ab = p.getAbilities();
        Vec3d desired = toward.lengthSquared() < 1.0E-6
                ? Vec3d.ZERO
                : toward.normalize().multiply(speed * speedJitter);
        if (p.isOnGround()) {
            desired = new Vec3d(desired.x, Math.max(desired.y, 0.3), desired.z);
        } else if (!ab.flying) {
            ab.flying = true;
            p.sendAbilitiesUpdate();
        }
        Vec3d cur = p.getVelocity();
        double accel = 0.26 + rng.nextDouble() * 0.08;
        p.setVelocity(cur.add(desired.subtract(cur).multiply(accel)));
    }

    private void brake(ClientPlayerEntity p) {
        Vec3d v = p.getVelocity();
        p.setVelocity(v.lengthSquared() < 1.0E-4 ? Vec3d.ZERO : v.multiply(0.55));
    }

    private static double speedFor(double d) {
        return d > FAR_DISTANCE ? 1.0 : 0.5;
    }

    // ------------------------------------------------------------------ eating
    private boolean beginEat(MinecraftClient mc, ClientPlayerEntity p) {
        int slot = findInHotbar(mc, p, s -> s.isOf(Items.GOLDEN_APPLE));
        if (slot < 0) return false;
        p.getInventory().setSelectedSlot(slot);
        resumeState = state;
        resumeTicks = stateTicks;
        eatStartCount = -1;
        eatSawUsing = false;
        setState(State.EAT);
        say(mc, "Low health, eating a golden apple.");
        return true;
    }

    private void tickEat(MinecraftClient mc, ClientPlayerEntity p) {
        brake(p);
        ItemStack held = p.getMainHandStack();
        boolean apple = held.isOf(Items.GOLDEN_APPLE);
        boolean using = p.isUsingItem();
        if (using) eatSawUsing = true;
        if (apple && eatStartCount < 0) eatStartCount = held.getCount();

        boolean eaten = !apple || (eatStartCount >= 0 && held.getCount() < eatStartCount);
        boolean finished = eatSawUsing && !using && stateTicks > 3;
        if (eaten || finished) {
            endEat(mc, true);
            return;
        }
        if (stateTicks > 90 || (!eatSawUsing && stateTicks > 12 + 6)) {
            endEat(mc, false);
            return;
        }
        if (stateTicks > 2 + rng.nextInt(3)) setUse(mc, true);
    }

    private void endEat(MinecraftClient mc, boolean ok) {
        setUse(mc, false);
        eatCooldown = ok ? 60 : 100;
        eatHealth = 7.0f + rng.nextInt(3);           // next time eat at 3.5 - 4.5 hearts
        state = resumeState;
        stateTicks = resumeTicks;
        if (!ok) say(mc, "Couldn't eat the golden apple, carrying on.");
    }

    private void setUse(MinecraftClient mc, boolean down) {
        if (mc != null && mc.options != null && (down || useHeld)) {
            mc.options.useKey.setPressed(down);
        }
        useHeld = down;
    }

    // ------------------------------------------------------------------ inventory helpers
    /** Finds a matching stack. Moves it into the hotbar if it is only in the main inventory. */
    private int findInHotbar(MinecraftClient mc, ClientPlayerEntity p, Predicate<ItemStack> match) {
        PlayerInventory inv = p.getInventory();
        for (int i = 0; i < 9; i++) {
            if (match.test(inv.getStack(i))) return i;
        }
        int src = -1;
        for (int i = 9; i < 36; i++) {
            if (match.test(inv.getStack(i))) { src = i; break; }
        }
        if (src < 0) return -1;
        int dst = -1;
        for (int i = 0; i < 9 && dst < 0; i++) {
            if (inv.getStack(i).isEmpty()) dst = i;
        }
        for (int i = 0; i < 9 && dst < 0; i++) {
            if (!inv.getStack(i).isIn(ItemTags.SWORDS)) dst = i;
        }
        if (dst < 0) return -1;
        mc.interactionManager.clickSlot(p.playerScreenHandler.syncId, src, dst, SlotActionType.SWAP, p);
        return dst;
    }

    private static boolean hasItem(ClientPlayerEntity p, Predicate<ItemStack> match) {
        PlayerInventory inv = p.getInventory();
        for (int i = 0; i < 36; i++) {
            if (match.test(inv.getStack(i))) return true;
        }
        return false;
    }

    private static boolean isMagmaItem(ItemStack s) {
        return s.isOf(Items.MAGMA_BLOCK);
    }

    private static boolean isScaffoldItem(ItemStack s) {
        return !s.isEmpty() && SCAFFOLD_ITEMS.contains(s.getItem()) && s.getItem() instanceof BlockItem;
    }

    private static boolean isDepositItem(ItemStack s) {
        return s.isOf(Items.GUNPOWDER) || s.isOf(Items.GHAST_TEAR);
    }

    private static boolean hasDepositItems(ClientPlayerEntity p) {
        return hasItem(p, GhastBotClient::isDepositItem);
    }

    private static boolean hasSword(ClientPlayerEntity p) {
        PlayerInventory inv = p.getInventory();
        for (int i = 0; i < 9; i++) {
            if (inv.getStack(i).isIn(ItemTags.SWORDS)) return true;
        }
        return false;
    }

    private static boolean selectSword(ClientPlayerEntity p) {
        PlayerInventory inv = p.getInventory();
        if (inv.getStack(inv.getSelectedSlot()).isIn(ItemTags.SWORDS)) return true;
        for (int i = 0; i < 9; i++) {
            if (inv.getStack(i).isIn(ItemTags.SWORDS)) {
                inv.setSelectedSlot(i);
                return true;
            }
        }
        return false;
    }

    // ------------------------------------------------------------------ idle
    private void tickIdle(MinecraftClient mc, ClientPlayerEntity p) {
        if (cooldown > 0) {
            cooldown--;
            idleLook(mc, p);
            return;
        }
        if (tryStartRepair(mc, p)) return;

        Entity ghast = findNearestGhast(mc, p);
        if (ghast == null) {
            idleLook(mc, p);
            return;
        }
        if (!hasSword(p)) {
            stop(mc, "no sword in your hotbar.");
            return;
        }
        target = ghast;
        stuckTicks = 0;
        stuckPos = p.getEntityPos();
        reactionWait = humanDelay(5, 16);          // "oh, a ghast" moment
        clearPath();
        setState(State.ATTACK);
        say(mc, "Ghast found, attacking.");
    }

    /** Looks around a little while waiting, like a player who is watching the farm. */
    private void idleLook(MinecraftClient mc, ClientPlayerEntity p) {
        if (--idleLookTimer <= 0) {
            idleLookTimer = 50 + rng.nextInt(120);
            double yaw = Math.toRadians(p.getYaw() + (rng.nextDouble() - 0.5) * 70.0);
            double pitch = Math.toRadians(MathHelper.clamp(p.getPitch() + (rng.nextDouble() - 0.5) * 30.0, -40, 40));
            idleLookPoint = p.getEyePos().add(
                    -Math.sin(yaw) * Math.cos(pitch) * 10.0, -Math.sin(pitch) * 10.0, Math.cos(yaw) * Math.cos(pitch) * 10.0);
        }
        if (idleLookPoint != null) {
            if (aimAt(mc, p, idleLookPoint) < 1.5) idleLookPoint = null;
        }
    }

    // ------------------------------------------------------------------ attack
    private void tickAttack(MinecraftClient mc, ClientPlayerEntity p) {
        if (target == null) { goIdle(); return; }
        if (target.isRemoved() || !target.isAlive()) {
            lastKillPos = target.getEntityPos();
            target = null;
            reactionWait = humanDelay(3, 10);
            setState(State.COLLECT);
            clearPath();
            return;
        }
        if (stateTicks > ATTACK_TIMEOUT) {
            say(mc, "Couldn't kill the ghast in time, giving up on it.");
            goIdle();
            return;
        }
        if (!selectSword(p)) { stop(mc, "no sword in your hotbar."); return; }
        if (deflectFireballs(mc, p)) return;

        Vec3d eye = p.getEyePos();
        Box box = target.getBoundingBox();
        double dist = Math.sqrt(box.squaredMagnitude(eye));
        Vec3d aim = jitteredCenter(box);
        double err = aimAt(mc, p, aim);

        if (reactionWait > 0) {
            reactionWait--;
            brake(p);
            return;
        }

        if (dist > 2.0) {
            boolean ok = navigate(mc, p, box, GHAST_GOAL_RADIUS, true, speedFor(dist), false);
            if (!ok) brake(p);
            Vec3d now = p.getEntityPos();
            if (now.subtract(stuckPos).length() < 0.05) {
                stuckTicks++;
            } else {
                stuckTicks = 0;
                stuckPos = now;
            }
            if (stuckTicks > STUCK_TICKS) {
                ignored.put(target, IGNORE_TICKS);
                say(mc, "Can't find a way around the blocks to this ghast, skipping it.");
                goIdle();
                return;
            }
        } else {
            stuckTicks = 0;
            brake(p);
        }

        if (dist <= ATTACK_REACH && err < 9.0 && attackWait <= 0
                && p.getAttackCooldownProgress(0.5f) >= attackThreshold && crosshairOn(p, box, ATTACK_REACH + 0.2)) {
            mc.interactionManager.attackEntity(p, target);
            p.swingHand(Hand.MAIN_HAND);
            attackWait = rng.nextInt(3);
            attackThreshold = 0.95f + rng.nextFloat() * 0.05f;
        }
    }

    /** True if the look direction really hits the box within reach. */
    private static boolean crosshairOn(ClientPlayerEntity p, Box box, double reach) {
        Vec3d eye = p.getEyePos();
        Vec3d end = eye.add(p.getRotationVector().multiply(reach));
        return box.expand(0.1).raycast(eye, end).isPresent();
    }

    private boolean deflectFireballs(MinecraftClient mc, ClientPlayerEntity p) {
        Box area = p.getBoundingBox().expand(FIREBALL_RANGE);
        List<? extends Entity> list = mc.world.getEntitiesByType(EntityType.FIREBALL, area, e -> e.isAlive());
        Entity best = null;
        double bestD = Double.MAX_VALUE;
        for (Entity e : list) {
            double d = e.squaredDistanceTo(p);
            if (d < bestD) { bestD = d; best = e; }
        }
        if (best == null) return false;
        Box fb = best.getBoundingBox();
        if (Math.sqrt(fb.squaredMagnitude(p.getEyePos())) > ATTACK_REACH) return false;

        brake(p);
        double err = aimAt(mc, p, fb.getCenter());
        if (fireballCooldown <= 0 && err < 10.0 && crosshairOn(p, fb, ATTACK_REACH + 0.2)) {
            mc.interactionManager.attackEntity(p, best);
            p.swingHand(Hand.MAIN_HAND);
            fireballCooldown = 3 + rng.nextInt(3);
        }
        return true;
    }

    // ------------------------------------------------------------------ collect / chest
    private void tickCollect(MinecraftClient mc, ClientPlayerEntity p) {
        if (stateTicks > COLLECT_TIMEOUT) { setState(State.OPEN_CHEST); return; }
        if (deflectFireballs(mc, p)) return;
        if (reactionWait > 0) { reactionWait--; brake(p); return; }

        Vec3d drop = findNearestDrop(mc, p);
        if (drop == null) {
            brake(p);
            if (stateTicks >= 10) setState(State.OPEN_CHEST);
            return;
        }
        Vec3d pos = p.getEntityPos().add(0.0, p.getHeight() / 2.0, 0.0);
        Vec3d hover = drop.add(0.0, DROP_HOVER, 0.0);
        Vec3d delta = hover.subtract(pos);
        double d = delta.length();
        if (d > 0.15) {
            if (d > 2.5) {
                Vec3d goal = hover.add(0.0, EYE_HEIGHT - p.getHeight() / 2.0, 0.0);
                boolean ok = navigate(mc, p, new Box(goal, goal), 1.2, false, speedFor(d), true);
                if (!ok) steer(p, delta, Math.min(0.5, d));
            } else {
                steer(p, delta, Math.min(0.5, d));
            }
        } else {
            brake(p);
        }
    }

    private void tickOpenChest(MinecraftClient mc, ClientPlayerEntity p) {
        brake(p);
        if (stateTicks == 1) {
            if (!hasDepositItems(p)) { goIdle(); return; }
            reactionWait = humanDelay(6, 20);
            return;
        }
        if (stateTicks == 2 + reactionWait && !(mc.currentScreen instanceof HandledScreen<?>)) {
            p.networkHandler.sendChatCommand(COMMAND);
            return;
        }
        Screen screen = mc.currentScreen;
        if (screen instanceof HandledScreen<?> hs) {
            ScreenHandler handler = hs.getScreenHandler();
            if (handler.syncId != 0) {
                queue.clear();
                for (Slot slot : handler.slots) {
                    if (slot.inventory != p.getInventory() || !isDepositItem(slot.getStack())) continue;
                    queue.add(slot.id);
                }
                clickDelay = humanDelay(4, 9);          // look at the chest for a moment
                finishing = false;
                setState(State.DEPOSIT);
                return;
            }
        }
        if (stateTicks > MENU_TIMEOUT + reactionWait) {
            stop(mc, "the chest didn't open after /ec (does that command exist here?).");
        }
    }

    private void tickDeposit(MinecraftClient mc, ClientPlayerEntity p) {
        Screen screen = mc.currentScreen;
        if (!(screen instanceof HandledScreen<?> hs)) { goIdle(); return; }
        ScreenHandler handler = hs.getScreenHandler();
        if (handler.syncId == 0) { goIdle(); return; }
        if (clickDelay > 0) { clickDelay--; return; }

        Integer slot = queue.pollFirst();
        if (slot != null) {
            if (isDepositItem(handler.getSlot(slot).getStack())) {
                mc.interactionManager.clickSlot(handler.syncId, slot, 0, SlotActionType.QUICK_MOVE, p);
            }
            clickDelay = humanDelay(2, 5);
            return;
        }
        if (!finishing) {
            finishing = true;
            clickDelay = humanDelay(5, 12);
            return;
        }
        boolean left = hasDepositItems(p);
        p.closeHandledScreen();
        if (left) stop(mc, "the chest looks full, some items are still in your inventory.");
        else goIdle();
    }

    private Vec3d findNearestDrop(MinecraftClient mc, ClientPlayerEntity p) {
        Box area = new Box(lastKillPos, lastKillPos).expand(DROP_RADIUS);
        List<ItemEntity> list = mc.world.getEntitiesByType(EntityType.ITEM, area,
                e -> e.isAlive() && isDepositItem(e.getStack()));
        ItemEntity best = null;
        double bestD = Double.MAX_VALUE;
        for (ItemEntity e : list) {
            double d = e.squaredDistanceTo(p);
            if (d < bestD) { bestD = d; best = e; }
        }
        return best == null ? null : best.getEntityPos();
    }

    private Entity findNearestGhast(MinecraftClient mc, ClientPlayerEntity p) {
        Box area = p.getBoundingBox().expand(SEARCH_RANGE);
        List<? extends Entity> list = mc.world.getEntitiesByType(EntityType.GHAST, area, e -> e.isAlive());
        Entity best = null;
        double bestD = Double.MAX_VALUE;
        for (Entity e : list) {
            if (ignored.containsKey(e)) continue;
            double d = e.squaredDistanceTo(p);
            if (d < bestD) { bestD = d; best = e; }
        }
        return best;
    }

    // ------------------------------------------------------------------ magma tracking
    private static boolean isMagma(BlockState s) {
        return s.isOf(Blocks.MAGMA_BLOCK);
    }

    /**
     * Incremental scan. Every pass walks the loaded chunks inside MAGMA_RANGE. A chunk section is only searched
     * block by block if its palette says it contains a magma block at all, so a pass is cheap.
     */
    private void scanMagmaStep(ClientWorld world, ClientPlayerEntity p) {
        if (scanIdx >= scanChunks.size()) {
            if (--scanPause > 0) return;
            scanPause = SCAN_PAUSE_TICKS;
            scanChunks = new ArrayList<>();
            scanIdx = 0;
            int pcx = MathHelper.floor(p.getX()) >> 4;
            int pcz = MathHelper.floor(p.getZ()) >> 4;
            int r = (MAGMA_RANGE >> 4) + 1;
            for (int dx = -r; dx <= r; dx++) {
                for (int dz = -r; dz <= r; dz++) {
                    scanChunks.add(new int[] { pcx + dx, pcz + dz });
                }
            }
            scanChunks.sort(Comparator.comparingInt(c -> {
                int ax = c[0] - pcx, az = c[1] - pcz;
                return ax * ax + az * az;
            }));
        }

        int py = MathHelper.floor(p.getY());
        int minY = py - MAGMA_Y_RANGE;
        int maxY = py + MAGMA_Y_RANGE;
        BlockPos.Mutable pos = new BlockPos.Mutable();

        for (int n = 0; n < SCAN_CHUNKS_PER_TICK && scanIdx < scanChunks.size(); n++, scanIdx++) {
            int[] c = scanChunks.get(scanIdx);
            Chunk chunk = world.getChunk(c[0], c[1], ChunkStatus.FULL, false);
            if (chunk == null) continue;
            ChunkSection[] sections = chunk.getSectionArray();
            int bottom = chunk.getBottomSectionCoord();
            for (int i = 0; i < sections.length; i++) {
                int baseY = (bottom + i) << 4;
                if (baseY + 15 < minY || baseY > maxY) continue;
                ChunkSection section = sections[i];
                if (section == null || !section.hasAny(GhastBotClient::isMagma)) continue;
                for (int x = 0; x < 16; x++) {
                    for (int z = 0; z < 16; z++) {
                        for (int y = 0; y < 16; y++) {
                            int wx = (c[0] << 4) + x, wy = baseY + y, wz = (c[1] << 4) + z;
                            if (isMagma(world.getBlockState(pos.set(wx, wy, wz)))) {
                                magmaSeen.add(key(wx, wy, wz));
                            }
                        }
                    }
                }
            }
        }
    }

    private void tickBlacklist() {
        Iterator<Map.Entry<Long, Integer>> it = holeBlacklist.entrySet().iterator();
        while (it.hasNext()) {
            Map.Entry<Long, Integer> e = it.next();
            int v = e.getValue() - 1;
            if (v <= 0) it.remove();
            else e.setValue(v);
        }
    }

    private void tickIgnored() {
        Iterator<Map.Entry<Entity, Integer>> it = ignored.entrySet().iterator();
        while (it.hasNext()) {
            Map.Entry<Entity, Integer> e = it.next();
            int v = e.getValue() - 1;
            if (v <= 0 || e.getKey().isRemoved()) it.remove();
            else e.setValue(v);
        }
    }

    /** Nearest remembered magma position that is empty now. */
    private long findHole(ClientWorld world, ClientPlayerEntity p) {
        Vec3d pos = p.getEntityPos();
        long best = Long.MIN_VALUE;
        double bestD = Double.MAX_VALUE;
        Iterator<Long> it = magmaSeen.iterator();
        while (it.hasNext()) {
            long k = it.next();
            int x = ux(k), y = uy(k), z = uz(k);
            double dx = x + 0.5 - pos.x, dy = y + 0.5 - pos.y, dz = z + 0.5 - pos.z;
            if (Math.abs(dx) > MAGMA_RANGE || Math.abs(dz) > MAGMA_RANGE || Math.abs(dy) > MAGMA_Y_RANGE + 16) continue;
            if (holeBlacklist.containsKey(k)) continue;
            if (!world.isChunkLoaded(x >> 4, z >> 4)) continue;      // not loaded is not the same as missing
            BlockPos bp = new BlockPos(x, y, z);
            if (isMagma(world.getBlockState(bp))) continue;
            if (!free(world, x, y, z)) { it.remove(); continue; }     // something else lives there now
            double d = dx * dx + dy * dy + dz * dz;
            if (d < bestD) { bestD = d; best = k; }
        }
        return best;
    }

    // ------------------------------------------------------------------ repair (placing magma)
    private boolean tryStartRepair(MinecraftClient mc, ClientPlayerEntity p) {
        if (--holeCheckTimer > 0) return false;
        holeCheckTimer = 10;

        ClientWorld world = mc.world;
        long hole = findHole(world, p);
        if (hole == Long.MIN_VALUE) return false;

        if (!hasItem(p, GhastBotClient::isMagmaItem)) {
            if (!warnedNoMagma) {
                warnedNoMagma = true;
                say(mc, "Some magma blocks were blown away but you have no magma blocks in your inventory.");
            }
            return false;
        }
        warnedNoMagma = false;
        if (!beginRepairFor(mc, p, hole)) return false;
        say(mc, "Refilling broken magma blocks.");
        setState(State.REPAIR);
        return true;
    }

    /** Plans the support chain for a hole. False if it can't be done (hole gets blacklisted). */
    private boolean beginRepairFor(MinecraftClient mc, ClientPlayerEntity p, long hole) {
        BlockPos hp = new BlockPos(ux(hole), uy(hole), uz(hole));
        List<BlockPos> chain = planSupport(mc.world, hp);
        if (chain == null) {
            holeBlacklist.put(hole, HOLE_BLACKLIST_TICKS);
            return false;
        }
        if (!chain.isEmpty() && !hasItem(p, GhastBotClient::isScaffoldItem)) {
            if (!warnedNoScaffold) {
                warnedNoScaffold = true;
                say(mc, "A magma hole has no block next to it. Put some cobblestone/netherrack in your inventory so I can build a support.");
            }
            holeBlacklist.put(hole, 200);
            return false;
        }
        warnedNoScaffold = false;
        repairTarget = hole;
        repairChain = chain;
        repairStep = 0;
        repairFails = 0;
        aimFails = 0;
        faceJitterA = (rng.nextDouble() - 0.5) * 0.6;
        faceJitterB = (rng.nextDouble() - 0.5) * 0.6;
        clickDelay = 0;
        placeWait = humanDelay(2, 6);
        clearPath();
        return true;
    }

    private void tickRepair(MinecraftClient mc, ClientPlayerEntity p) {
        if (deflectFireballs(mc, p)) return;
        ClientWorld world = mc.world;

        if (stateTicks > REPAIR_TIMEOUT) {
            say(mc, "Repairing is taking too long, going back to ghasts.");
            goIdle();
            return;
        }

        if (repairTarget == Long.MIN_VALUE) {
            long next = findHole(world, p);
            if (next == Long.MIN_VALUE || !hasItem(p, GhastBotClient::isMagmaItem) || !beginRepairFor(mc, p, next)) {
                goIdle();
                return;
            }
        }

        long hole = repairTarget;
        BlockPos holePos = new BlockPos(ux(hole), uy(hole), uz(hole));

        if (isMagma(world.getBlockState(holePos))) {         // done (or someone else filled it)
            if (supportPlaced > 0) {
                say(mc, "Placed magma (+" + supportPlaced + " support block" + (supportPlaced == 1 ? "" : "s") + ").");
                supportPlaced = 0;
            }
            repairTarget = Long.MIN_VALUE;
            placeWait = humanDelay(3, 9);
            return;
        }
        if (!free(world, holePos.getX(), holePos.getY(), holePos.getZ())) {
            magmaSeen.remove(hole);
            repairTarget = Long.MIN_VALUE;
            return;
        }

        // skip chain cells that are already filled
        while (repairStep < repairChain.size() && !free(world, repairChain.get(repairStep).getX(),
                repairChain.get(repairStep).getY(), repairChain.get(repairStep).getZ())) {
            repairStep++;
            repairFails = 0;
            aimFails = 0;
        }

        boolean placingMagma = repairStep >= repairChain.size();
        BlockPos cell = placingMagma ? holePos : repairChain.get(repairStep);

        // choose and hold the right item
        Predicate<ItemStack> need = placingMagma ? GhastBotClient::isMagmaItem : GhastBotClient::isScaffoldItem;
        int slot = findInHotbar(mc, p, need);
        if (slot < 0) {
            say(mc, placingMagma ? "Out of magma blocks, going back to ghasts." : "Out of support blocks, going back to ghasts.");
            holeBlacklist.put(hole, HOLE_BLACKLIST_TICKS);
            repairTarget = Long.MIN_VALUE;
            goIdle();
            return;
        }
        if (p.getInventory().getSelectedSlot() != slot) {
            p.getInventory().setSelectedSlot(slot);
            placeWait = Math.max(placeWait, humanDelay(2, 5));
        }

        // get in range
        Vec3d cellCenter = Vec3d.ofCenter(cell);
        double d = cellCenter.distanceTo(p.getEyePos());
        if (d > PLACE_REACH - 0.4) {
            boolean ok = navigate(mc, p, new Box(cellCenter, cellCenter), PLACE_APPROACH, false, speedFor(d), true);
            if (!ok) {
                holeBlacklist.put(hole, HOLE_BLACKLIST_TICKS);
                repairTarget = Long.MIN_VALUE;
            }
            return;
        }

        // don't stand in the cell we want to fill
        if (new Box(cell).intersects(p.getBoundingBox().expand(0.05))) {
            Vec3d away = p.getEntityPos().subtract(cellCenter);
            away = new Vec3d(away.x == 0 && away.z == 0 ? 1.0 : away.x, 0.0, away.z);
            steer(p, away, 0.3);
            return;
        }
        brake(p);

        // find a real face we can click from where we are
        BlockHitResult plan = pickFace(world, p, cell);
        if (plan == null) {
            aimFails++;
            faceJitterA = (rng.nextDouble() - 0.5) * 0.6;
            faceJitterB = (rng.nextDouble() - 0.5) * 0.6;
            if (aimFails > 60) {
                holeBlacklist.put(hole, HOLE_BLACKLIST_TICKS);
                repairTarget = Long.MIN_VALUE;
                return;
            }
            // shuffle position a little to get a different angle
            steer(p, new Vec3d(rng.nextGaussian(), rng.nextGaussian() * 0.5, rng.nextGaussian()), 0.2);
            return;
        }

        double err = aimAt(mc, p, plan.getPos());
        if (err > 2.5) return;                      // still turning the "mouse"
        if (placeWait > 0) return;                  // short human pause before clicking

        // click along the REAL look vector, exactly what a normal right click does
        BlockHitResult real = rayAlongLook(world, p, PLACE_REACH + 0.4);
        if (real.getType() != HitResult.Type.BLOCK
                || !real.getBlockPos().equals(plan.getBlockPos())
                || real.getSide() != plan.getSide()) {
            aimFails++;
            if (aimFails > 60) {
                holeBlacklist.put(hole, HOLE_BLACKLIST_TICKS);
                repairTarget = Long.MIN_VALUE;
            }
            return;
        }

        mc.interactionManager.interactBlock(p, Hand.MAIN_HAND, real);
        p.swingHand(Hand.MAIN_HAND);
        placeWait = humanDelay(3, 7);
        repairFails++;
        if (!placingMagma) supportPlaced++;

        if (repairFails > 6) {                       // clicked a lot and nothing appeared
            holeBlacklist.put(hole, HOLE_BLACKLIST_TICKS);
            repairTarget = Long.MIN_VALUE;
            supportPlaced = 0;
            say(mc, "Can't place a block at one of the holes, skipping it for a while.");
        }
    }

    private BlockHitResult rayAlongLook(ClientWorld world, ClientPlayerEntity p, double reach) {
        Vec3d eye = p.getEyePos();
        Vec3d end = eye.add(p.getRotationVector().multiply(reach));
        return world.raycast(new RaycastContext(eye, end, RaycastContext.ShapeType.OUTLINE,
                RaycastContext.FluidHandling.NONE, p));
    }

    /**
     * Looks at every solid neighbour of {@code cell} and returns the first face that can be reached and is
     * visible (a real raycast hits exactly that neighbour and that face). That is what makes this a normal
     * placement and not an air place.
     */
    private BlockHitResult pickFace(ClientWorld world, ClientPlayerEntity p, BlockPos cell) {
        Vec3d eye = p.getEyePos();
        BlockHitResult best = null;
        double bestD = Double.MAX_VALUE;
        for (Direction dir : Direction.values()) {
            BlockPos nb = cell.offset(dir);
            if (!solid(world, nb.getX(), nb.getY(), nb.getZ())) continue;
            Direction face = dir.getOpposite();                    // the side of nb that touches the cell
            Vec3d point = Vec3d.ofCenter(nb).add(face.getOffsetX() * 0.5, face.getOffsetY() * 0.5, face.getOffsetZ() * 0.5);
            point = switch (face.getAxis()) {
                case X -> point.add(0.0, faceJitterA, faceJitterB);
                case Y -> point.add(faceJitterA, 0.0, faceJitterB);
                case Z -> point.add(faceJitterA, faceJitterB, 0.0);
            };
            double dist = point.distanceTo(eye);
            if (dist > PLACE_REACH) continue;
            Vec3d end = eye.add(point.subtract(eye).normalize().multiply(PLACE_REACH + 0.4));
            BlockHitResult hit = world.raycast(new RaycastContext(eye, end, RaycastContext.ShapeType.OUTLINE,
                    RaycastContext.FluidHandling.NONE, p));
            if (hit.getType() != HitResult.Type.BLOCK) continue;
            if (!hit.getBlockPos().equals(nb) || hit.getSide() != face) continue;
            if (dist < bestD) { bestD = dist; best = hit; }
        }
        return best;
    }

    private static boolean hasSolidNeighbour(BlockView world, BlockPos pos) {
        for (Direction d : Direction.values()) {
            BlockPos n = pos.offset(d);
            if (solid(world, n.getX(), n.getY(), n.getZ())) return true;
        }
        return false;
    }

    /**
     * Empty list: the hole already touches a block, so a simple place works.
     * Otherwise a chain of free cells that ends next to a real block. The chain is placed from the anchored
     * cell towards the hole. Null if nothing is close enough.
     */
    private List<BlockPos> planSupport(ClientWorld world, BlockPos hole) {
        if (hasSolidNeighbour(world, hole)) return new ArrayList<>();

        Map<BlockPos, BlockPos> parent = new HashMap<>();
        Map<BlockPos, Integer> depth = new HashMap<>();
        Deque<BlockPos> q = new ArrayDeque<>();
        parent.put(hole, null);
        depth.put(hole, 0);
        q.add(hole);
        while (!q.isEmpty()) {
            BlockPos cur = q.poll();
            int dep = depth.get(cur);
            if (dep >= MAX_SUPPORT_BLOCKS) continue;
            for (Direction d : Direction.values()) {
                BlockPos n = cur.offset(d);
                if (parent.containsKey(n)) continue;
                if (!free(world, n.getX(), n.getY(), n.getZ())) continue;
                if (magmaSeen.contains(key(n.getX(), n.getY(), n.getZ()))) continue;   // don't wall up other holes
                parent.put(n, cur);
                depth.put(n, dep + 1);
                if (hasSolidNeighbour(world, n)) {
                    List<BlockPos> chain = new ArrayList<>();
                    BlockPos c = n;
                    while (c != null && !c.equals(hole)) {
                        chain.add(c);                       // anchored cell first, then towards the hole
                        c = parent.get(c);
                    }
                    return chain;
                }
                q.add(n);
            }
        }
        return null;
    }

    // ------------------------------------------------------------------ state helpers
    private void setState(State s) {
        state = s;
        stateTicks = 0;
    }

    private void goIdle() {
        target = null;
        cooldown = 25 + rng.nextInt(45);
        clearPath();
        setState(State.IDLE);
    }

    private void resetState() {
        target = null;
        queue.clear();
        cooldown = 0;
        clickDelay = 0;
        finishing = false;
        eatCooldown = 0;
        eatHealth = 8.0f;
        ignored.clear();
        holeBlacklist.clear();
        magmaSeen.clear();
        scanChunks = new ArrayList<>();
        scanIdx = 0;
        scanPause = 0;
        repairTarget = Long.MIN_VALUE;
        repairChain = new ArrayList<>();
        repairStep = 0;
        supportPlaced = 0;
        warnedNoMagma = false;
        warnedNoScaffold = false;
        holeCheckTimer = 0;
        reactionWait = 0;
        attackWait = 0;
        placeWait = 0;
        clearPath();
        setUse(MinecraftClient.getInstance(), false);
        setState(State.IDLE);
    }

    private void stop(MinecraftClient mc, String why) {
        enabled = false;
        resetState();
        say(mc, "Stopped: " + why);
    }

    private void say(MinecraftClient mc, String msg) {
        if (mc.player != null) mc.player.sendMessage(Text.literal("[Ghast Bot] " + msg), false);
    }

    // ------------------------------------------------------------------ world helpers
    private static boolean solid(BlockView world, int x, int y, int z) {
        BlockPos pos = new BlockPos(x, y, z);
        return !world.getBlockState(pos).getCollisionShape(world, pos).isEmpty();
    }

    private static boolean free(BlockView world, int x, int y, int z) {
        BlockPos pos = new BlockPos(x, y, z);
        BlockState s = world.getBlockState(pos);
        return s.getCollisionShape(world, pos).isEmpty() && s.getFluidState().isEmpty();
    }

    private static long key(int x, int y, int z) {
        return ((long) (x & 0x3FFFFFF) << 38) | ((long) (z & 0x3FFFFFF) << 12) | ((long) (y + 2048) & 0xFFFL);
    }

    private static int ux(long k) {
        long v = (k >>> 38) & 0x3FFFFFFL;
        return (int) (v >= 0x2000000L ? v - 0x4000000L : v);
    }

    private static int uz(long k) {
        long v = (k >>> 12) & 0x3FFFFFFL;
        return (int) (v >= 0x2000000L ? v - 0x4000000L : v);
    }

    private static int uy(long k) {
        return (int) (k & 0xFFFL) - 2048;
    }

    // ------------------------------------------------------------------ navigation (A* in 3D air)
    private void clearPath() {
        path.clear();
        pathIdx = 0;
        replanTimer = 0;
        planFound = false;
    }

    /**
     * Flies towards a box, around blocks. Returns false if there is no way.
     * {@code lookAhead}: also turn the camera along the flight direction like a player would.
     */
    private boolean navigate(MinecraftClient mc, ClientPlayerEntity p, Box goalBox, double radius,
                             boolean needLine, double speed, boolean lookAhead) {
        ClientWorld world = mc.world;
        if (--replanTimer <= 0) {
            plan(world, p, goalBox, radius, needLine);
            double far = goalBox.getCenter().distanceTo(p.getEyePos());
            replanTimer = planFound ? (far > 30.0 ? 20 : 8) : 30;
        }
        if (path.isEmpty()) {
            if (!planFound) return false;
            Vec3d to = goalBox.getCenter().subtract(p.getEyePos());
            steer(p, to, Math.min(0.2, to.length()));
            return true;
        }
        Vec3d pos = p.getEntityPos();
        while (pathIdx < path.size() && path.get(pathIdx).subtract(pos).length() < 0.5) {
            pathIdx++;
        }
        if (pathIdx >= path.size()) {
            brake(p);
            return true;
        }
        Vec3d wp = path.get(pathIdx);
        Vec3d to = wp.subtract(pos);
        steer(p, to, Math.min(speed, to.length() + 0.15));
        if (lookAhead && to.lengthSquared() > 0.01) {
            aimAt(mc, p, p.getEyePos().add(to.normalize().multiply(8.0)));
        }
        return true;
    }

    private void plan(ClientWorld world, ClientPlayerEntity p, Box goal, double radius, boolean needLine) {
        path.clear();
        pathIdx = 0;
        planFound = false;

        Vec3d pos = p.getEntityPos();
        int sx = MathHelper.floor(pos.x);
        int sy = MathHelper.floor(pos.y + 0.05);
        int sz = MathHelper.floor(pos.z);

        Map<Long, Node> nodes = new HashMap<>();
        Map<Long, Boolean> passCache = new HashMap<>();
        PriorityQueue<Node> open = new PriorityQueue<>((a, b) -> Double.compare(a.f, b.f));

        Node start = new Node(sx, sy, sz);
        start.h = heuristic(goal, radius, sx, sy, sz);
        start.f = start.h;
        nodes.put(key(sx, sy, sz), start);
        open.add(start);

        Node bestSoFar = start;
        Node found = null;
        int expanded = 0;
        int[][] dirs = {
                {1, 0, 0}, {-1, 0, 0}, {0, 0, 1}, {0, 0, -1},
                {1, 0, 1}, {1, 0, -1}, {-1, 0, 1}, {-1, 0, -1},
                {0, 1, 0}, {0, -1, 0}
        };

        while (!open.isEmpty()) {
            Node cur = open.poll();
            if (cur.closed) continue;
            cur.closed = true;
            if (isGoal(world, goal, radius, needLine, passCache, cur)) { found = cur; break; }
            if (cur.h < bestSoFar.h) bestSoFar = cur;
            if (++expanded >= MAX_NODES) break;

            for (int[] d : dirs) {
                int nx = cur.x + d[0], ny = cur.y + d[1], nz = cur.z + d[2];
                if (Math.abs(nx - sx) > PLAN_RADIUS_H || Math.abs(nz - sz) > PLAN_RADIUS_H
                        || Math.abs(ny - sy) > PLAN_RADIUS_V) continue;
                if (!passable(world, passCache, nx, ny, nz)) continue;
                double cost;
                if (d[1] != 0) {
                    cost = VERT_COST;
                } else if (d[0] != 0 && d[2] != 0) {
                    if (!passable(world, passCache, cur.x + d[0], cur.y, cur.z)
                            || !passable(world, passCache, cur.x, cur.y, cur.z + d[2])) continue;
                    cost = DIAG_COST;
                } else {
                    cost = 1.0;
                }
                double g = cur.g + cost;
                long k = key(nx, ny, nz);
                Node old = nodes.get(k);
                if (old != null && g >= old.g - 1.0E-9) continue;
                Node n = new Node(nx, ny, nz);
                n.g = g;
                n.h = heuristic(goal, radius, nx, ny, nz);
                n.f = n.g + n.h;
                n.parent = cur;
                if (old != null) old.closed = true;
                nodes.put(k, n);
                open.add(n);
            }
        }

        Node end;
        if (found != null) {
            end = found;
            planFound = true;
        } else {
            while (!open.isEmpty() && open.peek().closed) open.poll();
            end = open.isEmpty() ? bestSoFar : open.peek();
        }
        List<Vec3d> rev = new ArrayList<>();
        for (Node c = end; c != null && c != start; c = c.parent) {
            rev.add(new Vec3d(c.x + 0.5, c.y, c.z + 0.5));
        }
        for (int i = rev.size() - 1; i >= 0; i--) path.add(rev.get(i));
    }

    private static double heuristic(Box goal, double radius, int x, int y, int z) {
        double cx = x + 0.5, cy = y + EYE_HEIGHT, cz = z + 0.5;
        double dx = Math.max(Math.max(goal.minX - cx, 0.0), cx - goal.maxX);
        double dy = Math.max(Math.max(goal.minY - cy, 0.0), cy - goal.maxY);
        double dz = Math.max(Math.max(goal.minZ - cz, 0.0), cz - goal.maxZ);
        double horizontal = Math.sqrt(dx * dx + dz * dz);
        return Math.max(0.0, horizontal - radius) + VERT_COST * Math.max(0.0, dy - radius);
    }

    private static boolean isGoal(BlockView world, Box goal, double radius, boolean needLine,
                                  Map<Long, Boolean> cache, Node n) {
        double ex = n.x + 0.5, ey = n.y + EYE_HEIGHT, ez = n.z + 0.5;
        double cx = Math.min(Math.max(ex, goal.minX), goal.maxX);
        double cy = Math.min(Math.max(ey, goal.minY), goal.maxY);
        double cz = Math.min(Math.max(ez, goal.minZ), goal.maxZ);
        double dx = cx - ex, dy = cy - ey, dz = cz - ez;
        if (Math.sqrt(dx * dx + dy * dy + dz * dz) > radius) return false;
        if (!passable(world, cache, n.x, n.y, n.z)) return false;
        return !needLine || clearLine(world, ex, ey, ez, cx, cy, cz);
    }

    private static boolean clearLine(BlockView world, double x1, double y1, double z1, double x2, double y2, double z2) {
        double dx = x2 - x1, dy = y2 - y1, dz = z2 - z1;
        int steps = (int) Math.ceil(Math.sqrt(dx * dx + dy * dy + dz * dz) / 0.4);
        for (int i = 1; i < steps; i++) {
            double t = (double) i / steps;
            if (!free(world, MathHelper.floor(x1 + dx * t), MathHelper.floor(y1 + dy * t), MathHelper.floor(z1 + dz * t))) {
                return false;
            }
        }
        return true;
    }

    private static boolean passable(BlockView world, Map<Long, Boolean> cache, int x, int y, int z) {
        long k = key(x, y, z);
        Boolean c = cache.get(k);
        if (c != null) return c;
        boolean ok = free(world, x, y, z) && free(world, x, y + 1, z);
        cache.put(k, ok);
        return ok;
    }

    private static final class Node {
        final int x, y, z;
        double g, h, f;
        Node parent;
        boolean closed;

        Node(int x, int y, int z) {
            this.x = x;
            this.y = y;
            this.z = z;
        }
    }
}
