import InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport.RegToTM

/-!
# Primitive Recursive Functions to Register Machine Compiler

This module defines the 5-constructor Kleene primitive recursive basis `PR m f` on
`(Fin m → ℕ) → ℕ`, compiles every `PR m f` into a composable register-machine block
`RegBlock (m + 1 + W)` preserving its inputs and clearing its scratch registers, connects
`PR 7` directly to `regProg_to_turingMachine`, and provides closure lemmas for arithmetic,
comparisons, division, powers, factorials, bounded sums, bounded maxima, and `floorLog2Div`.
-/

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport

open InfoTheory.Problems.BscFeedbackReliabilityFunction

/-! ### 1. Composable Register Machine Blocks (`RegBlock`) -/

inductive BlockInstr (K L : ℕ) where
  | inc (r : Fin K) (next : Fin (L + 1))
  | decj (r : Fin K) (ifZero ifPos : Fin (L + 1))

structure RegBlock (K : ℕ) where
  len : ℕ
  code : Fin len → BlockInstr K len

/-- Big-step evaluation of a `RegBlock K`, terminating at exit PC `Fin.last B.len`. -/
inductive BlockEval {K : ℕ} (B : RegBlock K) :
    Fin (B.len + 1) → (Fin K → ℕ) → (Fin K → ℕ) → Prop where
  | exit {regs} :
      BlockEval B (Fin.last B.len) regs regs
  | inc {pc : Fin B.len} {r next regs regs'} :
      B.code pc = .inc r next →
      BlockEval B next (Function.update regs r (regs r + 1)) regs' →
      BlockEval B pc.castSucc regs regs'
  | decZero {pc : Fin B.len} {r z p regs regs'} :
      B.code pc = .decj r z p →
      regs r = 0 →
      BlockEval B z regs regs' →
      BlockEval B pc.castSucc regs regs'
  | decPos {pc : Fin B.len} {r z p v regs regs'} :
      B.code pc = .decj r z p →
      regs r = v + 1 →
      BlockEval B p (Function.update regs r v) regs' →
      BlockEval B pc.castSucc regs regs'

/-- Convert a `RegBlock K` and output register `outReg` into a halting `RegProg K`
    returning `decide (regs' outReg ≠ 0)`. -/
def RegBlock.toProg {K : ℕ} (B : RegBlock K) (outReg : Fin K) : RegProg K where
  numInstr := B.len + 3
  hpos := by omega
  code pc :=
    if h : pc.1 < B.len then
      match B.code ⟨pc.1, h⟩ with
      | .inc r next => .inc r ⟨next.1, by omega⟩
      | .decj r z p => .decj r ⟨z.1, by omega⟩ ⟨p.1, by omega⟩
    else if pc.1 = B.len then
      .decj outReg ⟨B.len + 1, by omega⟩ ⟨B.len + 2, by omega⟩
    else if pc.1 = B.len + 1 then
      .halt false
    else
      .halt true

@[simp] lemma RegBlock.toProg_numInstr {K : ℕ} (B : RegBlock K) (outReg : Fin K) :
    (B.toProg outReg).numInstr = B.len + 3 := rfl

lemma RegBlock.toProg_halts {K : ℕ} (B : RegBlock K) (outReg : Fin K)
    {pc : Fin (B.len + 1)} {regs regs' : Fin K → ℕ}
    (he : BlockEval B pc regs regs') :
    RegHalts (B.toProg outReg) ⟨pc.1, by simp; omega⟩ regs (decide (regs' outReg ≠ 0)) := by
  induction he with
  | @exit regs =>
    have hcode_check : (B.toProg outReg).code ⟨B.len, by simp⟩ =
        .decj outReg ⟨B.len + 1, by simp⟩ ⟨B.len + 2, by simp⟩ := by
      simp [RegBlock.toProg]
    have hcode_f : (B.toProg outReg).code ⟨B.len + 1, by simp⟩ = .halt false := by
      simp [RegBlock.toProg]
    have hcode_t : (B.toProg outReg).code ⟨B.len + 2, by simp⟩ = .halt true := by
      simp [RegBlock.toProg]
    cases hv : regs outReg with
    | zero =>
      simpa [Fin.last, hv] using
        RegHalts.decZero hcode_check hv (RegHalts.halt hcode_f)
    | succ v =>
      simpa [Fin.last, hv] using
        RegHalts.decPos hcode_check hv (RegHalts.halt hcode_t)
  | @inc pc r next regs regs' hcode _ ih =>
    have hc : (B.toProg outReg).code ⟨pc.1, by simp; omega⟩ = .inc r ⟨next.1, by simp; omega⟩ := by
      simp [RegBlock.toProg, pc.2, hcode]
    exact RegHalts.inc hc ih
  | @decZero pc r z p regs regs' hcode h0 _ ih =>
    have hc : (B.toProg outReg).code ⟨pc.1, by simp; omega⟩ =
        .decj r ⟨z.1, by simp; omega⟩ ⟨p.1, by simp; omega⟩ := by
      simp [RegBlock.toProg, pc.2, hcode]
    exact RegHalts.decZero hc h0 ih
  | @decPos pc r z p v regs regs' hcode hv _ ih =>
    have hc : (B.toProg outReg).code ⟨pc.1, by simp; omega⟩ =
        .decj r ⟨z.1, by simp; omega⟩ ⟨p.1, by simp; omega⟩ := by
      simp [RegBlock.toProg, pc.2, hcode]
    exact RegHalts.decPos hc hv ih

/-! ### 2. Block Combinators: `noop`, `inc1`, `seq`, `whilePos`, `mapRegs` -/

def RegBlock.noop {K : ℕ} : RegBlock K where
  len := 0
  code := Fin.elim0

@[simp] lemma RegBlock.noop_len {K : ℕ} : (RegBlock.noop (K := K)).len = 0 := rfl

lemma RegBlock.noop_eval {K : ℕ} (regs : Fin K → ℕ) :
    BlockEval (RegBlock.noop (K := K)) ⟨0, Nat.zero_lt_succ 0⟩ regs regs :=
  BlockEval.exit

def RegBlock.inc1 {K : ℕ} (r : Fin K) : RegBlock K where
  len := 1
  code _ := .inc r (Fin.last 1)

@[simp] lemma RegBlock.inc1_len {K : ℕ} (r : Fin K) : (RegBlock.inc1 r).len = 1 := rfl

lemma RegBlock.inc1_eval {K : ℕ} (r : Fin K) (regs : Fin K → ℕ) :
    BlockEval (RegBlock.inc1 r) ⟨0, Nat.zero_lt_succ _⟩ regs (Function.update regs r (regs r + 1)) :=
  BlockEval.inc (pc := ⟨0, by simp⟩) rfl BlockEval.exit

def RegBlock.seq {K : ℕ} (B₁ B₂ : RegBlock K) : RegBlock K where
  len := B₁.len + B₂.len
  code pc :=
    if h : pc.1 < B₁.len then
      match B₁.code ⟨pc.1, h⟩ with
      | .inc r next => .inc r ⟨next.1, by omega⟩
      | .decj r z p => .decj r ⟨z.1, by omega⟩ ⟨p.1, by omega⟩
    else
      match B₂.code ⟨pc.1 - B₁.len, by omega⟩ with
      | .inc r next => .inc r ⟨B₁.len + next.1, by omega⟩
      | .decj r z p => .decj r ⟨B₁.len + z.1, by omega⟩ ⟨B₁.len + p.1, by omega⟩

@[simp] lemma RegBlock.seq_len {K : ℕ} (B₁ B₂ : RegBlock K) :
    (B₁.seq B₂).len = B₁.len + B₂.len := rfl

lemma RegBlock.seq_right {K : ℕ} (B₁ B₂ : RegBlock K)
    {pc : Fin (B₂.len + 1)} {regs regs' : Fin K → ℕ}
    (he : BlockEval B₂ pc regs regs') :
    BlockEval (B₁.seq B₂) ⟨B₁.len + pc.1, by simp; omega⟩ regs regs' := by
  induction he with
  | exit =>
    exact BlockEval.exit
  | @inc pc r next regs regs' hcode _ ih =>
    have hnot : ¬ B₁.len + pc.1 < B₁.len := by omega
    have hsub : B₁.len + pc.1 - B₁.len = pc.1 := Nat.add_sub_cancel_left _ _
    have hc : (B₁.seq B₂).code ⟨B₁.len + pc.1, by simp⟩ =
        .inc r ⟨B₁.len + next.1, by simp; omega⟩ := by
      simp [RegBlock.seq, hnot, hsub, hcode]
    exact BlockEval.inc (pc := ⟨B₁.len + pc.1, by simp⟩) hc ih
  | @decZero pc r z p regs regs' hcode h0 _ ih =>
    have hnot : ¬ B₁.len + pc.1 < B₁.len := by omega
    have hsub : B₁.len + pc.1 - B₁.len = pc.1 := Nat.add_sub_cancel_left _ _
    have hc : (B₁.seq B₂).code ⟨B₁.len + pc.1, by simp⟩ =
        .decj r ⟨B₁.len + z.1, by simp; omega⟩ ⟨B₁.len + p.1, by simp; omega⟩ := by
      simp [RegBlock.seq, hnot, hsub, hcode]
    exact BlockEval.decZero (pc := ⟨B₁.len + pc.1, by simp⟩) hc h0 ih
  | @decPos pc r z p v regs regs' hcode hv _ ih =>
    have hnot : ¬ B₁.len + pc.1 < B₁.len := by omega
    have hsub : B₁.len + pc.1 - B₁.len = pc.1 := Nat.add_sub_cancel_left _ _
    have hc : (B₁.seq B₂).code ⟨B₁.len + pc.1, by simp⟩ =
        .decj r ⟨B₁.len + z.1, by simp; omega⟩ ⟨B₁.len + p.1, by simp; omega⟩ := by
      simp [RegBlock.seq, hnot, hsub, hcode]
    exact BlockEval.decPos (pc := ⟨B₁.len + pc.1, by simp⟩) hc hv ih

lemma RegBlock.seq_left {K : ℕ} (B₁ B₂ : RegBlock K)
    {pc : Fin (B₁.len + 1)} {regs₁ regs₂ regs₃ : Fin K → ℕ}
    (he₁ : BlockEval B₁ pc regs₁ regs₂)
    (he₂ : BlockEval B₂ ⟨0, Nat.zero_lt_succ _⟩ regs₂ regs₃) :
    BlockEval (B₁.seq B₂) ⟨pc.1, by simp; omega⟩ regs₁ regs₃ := by
  induction he₁ with
  | exit =>
    simpa [Fin.last] using RegBlock.seq_right B₁ B₂ he₂
  | @inc pc r next regs regs' hcode _ ih =>
    have hc : (B₁.seq B₂).code ⟨pc.1, by simp; omega⟩ = .inc r ⟨next.1, by simp; omega⟩ := by
      simp [RegBlock.seq, pc.2, hcode]
    exact BlockEval.inc (pc := ⟨pc.1, by simp; omega⟩) hc (ih he₂)
  | @decZero pc r z p regs regs' hcode h0 _ ih =>
    have hc : (B₁.seq B₂).code ⟨pc.1, by simp; omega⟩ =
        .decj r ⟨z.1, by simp; omega⟩ ⟨p.1, by simp; omega⟩ := by
      simp [RegBlock.seq, pc.2, hcode]
    exact BlockEval.decZero (pc := ⟨pc.1, by simp; omega⟩) hc h0 (ih he₂)
  | @decPos pc r z p v regs regs' hcode hv _ ih =>
    have hc : (B₁.seq B₂).code ⟨pc.1, by simp; omega⟩ =
        .decj r ⟨z.1, by simp; omega⟩ ⟨p.1, by simp; omega⟩ := by
      simp [RegBlock.seq, pc.2, hcode]
    exact BlockEval.decPos (pc := ⟨pc.1, by simp; omega⟩) hc hv (ih he₂)

lemma RegBlock.seq_eval {K : ℕ} {B₁ B₂ : RegBlock K} {regs₁ regs₂ regs₃ : Fin K → ℕ}
    (he₁ : BlockEval B₁ ⟨0, Nat.zero_lt_succ _⟩ regs₁ regs₂)
    (he₂ : BlockEval B₂ ⟨0, Nat.zero_lt_succ _⟩ regs₂ regs₃) :
    BlockEval (B₁.seq B₂) ⟨0, Nat.zero_lt_succ _⟩ regs₁ regs₃ :=
  RegBlock.seq_left B₁ B₂ he₁ he₂

/-- Target remapper for `whilePos`: exit `L` jumps back to `0`, internal `t < L` shifts to `1 + t`. -/
def loopTarget (L : ℕ) (t : Fin (L + 1)) : Fin (1 + L + 1) :=
  if t.1 = L then ⟨0, by omega⟩ else ⟨1 + t.1, by omega⟩

/-- Loop: while `regs r > 0`, decrement `r` and execute `body`. -/
def RegBlock.whilePos {K : ℕ} (r : Fin K) (body : RegBlock K) : RegBlock K where
  len := 1 + body.len
  code pc :=
    if h0 : pc.1 = 0 then
      .decj r (Fin.last (1 + body.len)) (loopTarget body.len ⟨0, Nat.zero_lt_succ _⟩)
    else
      match body.code ⟨pc.1 - 1, by omega⟩ with
      | .inc r' next => .inc r' (loopTarget body.len next)
      | .decj r' z p => .decj r' (loopTarget body.len z) (loopTarget body.len p)

@[simp] lemma RegBlock.whilePos_len {K : ℕ} (r : Fin K) (body : RegBlock K) :
    (body.whilePos r).len = 1 + body.len := rfl

lemma RegBlock.whilePos_body {K : ℕ} (r : Fin K) (body : RegBlock K)
    {pc : Fin (body.len + 1)} {regs₁ regs₂ regs₃ : Fin K → ℕ}
    (hb : BlockEval body pc regs₁ regs₂)
    (hrest : BlockEval (body.whilePos r) ⟨0, Nat.zero_lt_succ _⟩ regs₂ regs₃) :
    BlockEval (body.whilePos r) (loopTarget body.len pc) regs₁ regs₃ := by
  induction hb with
  | exit =>
    have h0 : loopTarget body.len (Fin.last body.len) = ⟨0, Nat.zero_lt_succ _⟩ := by
      apply Fin.ext; simp [loopTarget]
    rw [h0]; exact hrest
  | @inc pc r' next regs regs' hcode _ ih =>
    have hne : pc.1 ≠ body.len := Nat.ne_of_lt pc.2
    have hlt : loopTarget body.len pc.castSucc = (⟨1 + pc.1, by simp⟩ : Fin (body.whilePos r).len).castSucc := by
      apply Fin.ext; simp [loopTarget, hne]
    rw [hlt]
    have hc : (body.whilePos r).code ⟨1 + pc.1, by simp⟩ =
        .inc r' (loopTarget body.len next) := by
      simp [RegBlock.whilePos, hcode]
    exact BlockEval.inc hc (ih hrest)
  | @decZero pc r' z p regs regs' hcode h0 _ ih =>
    have hne : pc.1 ≠ body.len := Nat.ne_of_lt pc.2
    have hlt : loopTarget body.len pc.castSucc = (⟨1 + pc.1, by simp⟩ : Fin (body.whilePos r).len).castSucc := by
      apply Fin.ext; simp [loopTarget, hne]
    rw [hlt]
    have hc : (body.whilePos r).code ⟨1 + pc.1, by simp⟩ =
        .decj r' (loopTarget body.len z) (loopTarget body.len p) := by
      simp [RegBlock.whilePos, hcode]
    exact BlockEval.decZero hc h0 (ih hrest)
  | @decPos pc r' z p v regs regs' hcode hv _ ih =>
    have hne : pc.1 ≠ body.len := Nat.ne_of_lt pc.2
    have hlt : loopTarget body.len pc.castSucc = (⟨1 + pc.1, by simp⟩ : Fin (body.whilePos r).len).castSucc := by
      apply Fin.ext; simp [loopTarget, hne]
    rw [hlt]
    have hc : (body.whilePos r).code ⟨1 + pc.1, by simp⟩ =
        .decj r' (loopTarget body.len z) (loopTarget body.len p) := by
      simp [RegBlock.whilePos, hcode]
    exact BlockEval.decPos hc hv (ih hrest)

lemma RegBlock.whilePos_zero {K : ℕ} (r : Fin K) (body : RegBlock K)
    {regs : Fin K → ℕ} (h0 : regs r = 0) :
    BlockEval (body.whilePos r) ⟨0, Nat.zero_lt_succ _⟩ regs regs := by
  have hc : (body.whilePos r).code ⟨0, by simp⟩ =
      .decj r (Fin.last (1 + body.len)) (loopTarget body.len ⟨0, Nat.zero_lt_succ _⟩) := by
    simp [RegBlock.whilePos]
  exact BlockEval.decZero (pc := ⟨0, by simp⟩) hc h0 BlockEval.exit

lemma RegBlock.whilePos_step {K : ℕ} (r : Fin K) (body : RegBlock K)
    {n : ℕ} {regs regs₁ regs₂ : Fin K → ℕ} (hn : regs r = n + 1)
    (hb : BlockEval body ⟨0, Nat.zero_lt_succ _⟩ (Function.update regs r n) regs₁)
    (hrest : BlockEval (body.whilePos r) ⟨0, Nat.zero_lt_succ _⟩ regs₁ regs₂) :
    BlockEval (body.whilePos r) ⟨0, Nat.zero_lt_succ _⟩ regs regs₂ := by
  have hc : (body.whilePos r).code ⟨0, by simp⟩ =
      .decj r (Fin.last (1 + body.len)) (loopTarget body.len ⟨0, Nat.zero_lt_succ _⟩) := by
    simp [RegBlock.whilePos]
  exact BlockEval.decPos (pc := ⟨0, by simp⟩) hc hn (RegBlock.whilePos_body r body hb hrest)

/-- Remap registers of a `RegBlock K₁` along an injection `f : Fin K₁ → Fin K₂`. -/
def RegBlock.mapRegs {K₁ K₂ : ℕ} (f : Fin K₁ → Fin K₂) (B : RegBlock K₁) : RegBlock K₂ where
  len := B.len
  code pc :=
    match B.code pc with
    | .inc r next => .inc (f r) next
    | .decj r z p => .decj (f r) z p

lemma RegBlock.mapRegs_eval {K₁ K₂ : ℕ} (f : Fin K₁ → Fin K₂) (hf : Function.Injective f)
    (B : RegBlock K₁) {pc : Fin (B.len + 1)} {regs₁ regs₁' : Fin K₁ → ℕ}
    (he : BlockEval B pc regs₁ regs₁') :
    ∀ regs₂ : Fin K₂ → ℕ, (∀ i, regs₂ (f i) = regs₁ i) →
      ∃ regs₂' : Fin K₂ → ℕ,
        (∀ i, regs₂' (f i) = regs₁' i) ∧
        (∀ j, (∀ i, f i ≠ j) → regs₂' j = regs₂ j) ∧
        BlockEval (B.mapRegs f) pc regs₂ regs₂' := by
  induction he with
  | exit =>
    intro regs₂ hmatch
    exact ⟨regs₂, hmatch, fun _ _ => rfl, BlockEval.exit⟩
  | @inc pc r next regs regs' hcode _ ih =>
    intro regs₂ hmatch
    have hc : (B.mapRegs f).code pc = .inc (f r) next := by simp [RegBlock.mapRegs, hcode]
    have hmatch' : ∀ i, Function.update regs₂ (f r) (regs₂ (f r) + 1) (f i) =
        Function.update regs r (regs r + 1) i := by
      intro i
      by_cases hi : i = r
      · subst hi; simp [hmatch]
      · have hne : f i ≠ f r := fun h => hi (hf h)
        simp [hi, hne, hmatch]
    obtain ⟨regs₂', hm', hun, hev⟩ := ih _ hmatch'
    refine ⟨regs₂', hm', fun j hj => ?_, BlockEval.inc hc hev⟩
    rw [hun j hj]
    have hne : j ≠ f r := Ne.symm (hj r)
    simp [hne]
  | @decZero pc r z p regs regs' hcode h0 _ ih =>
    intro regs₂ hmatch
    have hc : (B.mapRegs f).code pc = .decj (f r) z p := by simp [RegBlock.mapRegs, hcode]
    obtain ⟨regs₂', hm', hun, hev⟩ := ih regs₂ hmatch
    exact ⟨regs₂', hm', hun, BlockEval.decZero hc (by rw [hmatch, h0]) hev⟩
  | @decPos pc r z p v regs regs' hcode hv _ ih =>
    intro regs₂ hmatch
    have hc : (B.mapRegs f).code pc = .decj (f r) z p := by simp [RegBlock.mapRegs, hcode]
    have hmatch' : ∀ i, Function.update regs₂ (f r) v (f i) = Function.update regs r v i := by
      intro i
      by_cases hi : i = r
      · subst hi; simp
      · have hne : f i ≠ f r := fun h => hi (hf h)
        simp [hi, hne, hmatch]
    obtain ⟨regs₂', hm', hun, hev⟩ := ih _ hmatch'
    refine ⟨regs₂', hm', fun j hj => ?_, BlockEval.decPos hc (by rw [hmatch, hv]) hev⟩
    rw [hun j hj]
    have hne : j ≠ f r := Ne.symm (hj r)
    simp [hne]

/-- Sequential composition of `n` indexed blocks `bs 0 ; bs 1 ; ... ; bs (n - 1)`. -/
def seqUpTo {K : ℕ} : (n : ℕ) → (Fin n → RegBlock K) → RegBlock K
  | 0, _ => .noop
  | n + 1, bs => (seqUpTo n (fun i => bs i.castSucc)).seq (bs (Fin.last n))

lemma seqUpTo_eval {K : ℕ} :
    ∀ (n : ℕ) (bs : Fin n → RegBlock K) (st : Fin (n + 1) → (Fin K → ℕ)),
      (∀ i : Fin n, BlockEval (bs i) ⟨0, Nat.zero_lt_succ _⟩ (st i.castSucc) (st i.succ)) →
      BlockEval (seqUpTo n bs) ⟨0, Nat.zero_lt_succ _⟩ (st ⟨0, Nat.zero_lt_succ _⟩) (st (Fin.last n))
  | 0, _, _, _ => BlockEval.exit
  | n + 1, bs, st, hstep => by
    have hpre := seqUpTo_eval n (fun i => bs i.castSucc) (fun i => st i.castSucc)
      (fun i => hstep i.castSucc)
    have hlast := hstep (Fin.last n)
    exact RegBlock.seq_eval hpre hlast

/-! ### 3. Primitive Register Operations: `clearReg`, `moveAdd`, `moveAdd2`, `copyReg` -/

def clearReg {K : ℕ} (r : Fin K) : RegBlock K :=
  RegBlock.whilePos r .noop

lemma clearReg_eval {K : ℕ} (r : Fin K) (regs : Fin K → ℕ) :
    BlockEval (clearReg r) ⟨0, Nat.zero_lt_succ _⟩ regs (Function.update regs r 0) := by
  suffices ∀ n (regs : Fin K → ℕ), regs r = n →
      BlockEval (clearReg r) ⟨0, Nat.zero_lt_succ _⟩ regs (Function.update regs r 0) from
    this (regs r) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs h0
    have hupd : Function.update regs r 0 = regs := by
      funext i; by_cases hi : i = r <;> simp [hi, h0]
    rw [hupd]
    exact RegBlock.whilePos_zero r .noop h0
  | succ n ih =>
    intro regs hn
    have hupd : Function.update (Function.update regs r n) r 0 = Function.update regs r 0 := by
      simp [Function.update_idem]
    have hrest := ih (Function.update regs r n) (by simp)
    rw [hupd] at hrest
    exact RegBlock.whilePos_step r .noop hn (RegBlock.noop_eval _) hrest

def moveAdd {K : ℕ} (src dst : Fin K) : RegBlock K :=
  RegBlock.whilePos src (.inc1 dst)

lemma moveAdd_eval {K : ℕ} {src dst : Fin K} (hne : src ≠ dst) (regs : Fin K → ℕ) :
    BlockEval (moveAdd src dst) ⟨0, Nat.zero_lt_succ _⟩ regs
      (Function.update (Function.update regs dst (regs dst + regs src)) src 0) := by
  suffices ∀ n (regs : Fin K → ℕ), regs src = n →
      BlockEval (moveAdd src dst) ⟨0, Nat.zero_lt_succ _⟩ regs
        (Function.update (Function.update regs dst (regs dst + n)) src 0) by
    simpa using this (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs h0
    have heq : Function.update (Function.update regs dst (regs dst + 0)) src 0 = regs := by
      funext i
      by_cases h1 : i = src
      · subst h1; simp [h0]
      · by_cases h2 : i = dst
        · subst h2; simp [h1]
        · simp [h1]
    rw [heq]
    exact RegBlock.whilePos_zero src (.inc1 dst) h0
  | succ n ih =>
    intro regs hn
    set regs1 := Function.update regs src n
    set regs2 := Function.update regs1 dst (regs1 dst + 1)
    have hsrc2 : regs2 src = n := by simp [regs2, regs1, hne]
    have hrest := ih regs2 hsrc2
    have heq : Function.update (Function.update regs2 dst (regs2 dst + n)) src 0 =
        Function.update (Function.update regs dst (regs dst + (n + 1))) src 0 := by
      funext i
      by_cases h1 : i = src
      · subst h1; simp
      · by_cases h2 : i = dst
        · subst h2
          simp [regs2, regs1, hne.symm]
          omega
        · simp [regs2, regs1, h1, h2]
    rw [heq] at hrest
    exact RegBlock.whilePos_step src (.inc1 dst) hn (RegBlock.inc1_eval dst regs1) hrest

def moveAdd2 {K : ℕ} (src dst1 dst2 : Fin K) : RegBlock K :=
  RegBlock.whilePos src ((RegBlock.inc1 dst1).seq (.inc1 dst2))

lemma moveAdd2_eval {K : ℕ} {src dst1 dst2 : Fin K}
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h3 : dst1 ≠ dst2) (regs : Fin K → ℕ) :
    BlockEval (moveAdd2 src dst1 dst2) ⟨0, Nat.zero_lt_succ _⟩ regs
      (Function.update
        (Function.update
          (Function.update regs dst1 (regs dst1 + regs src))
          dst2 (regs dst2 + regs src))
        src 0) := by
  suffices ∀ n (regs : Fin K → ℕ), regs src = n →
      BlockEval (moveAdd2 src dst1 dst2) ⟨0, Nat.zero_lt_succ _⟩ regs
        (Function.update
          (Function.update
            (Function.update regs dst1 (regs dst1 + n))
            dst2 (regs dst2 + n))
          src 0) by
    simpa using this (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs h0
    have heq : Function.update (Function.update (Function.update regs dst1 (regs dst1 + 0))
        dst2 (regs dst2 + 0)) src 0 = regs := by
      funext i
      by_cases hs : i = src
      · subst hs; simp [h0]
      · by_cases hd2 : i = dst2
        · subst hd2; simp [hs]
        · by_cases hd1 : i = dst1
          · subst hd1; simp [hs]
          · simp [hs]
    rw [heq]
    exact RegBlock.whilePos_zero src _ h0
  | succ n ih =>
    intro regs hn
    set r1 := Function.update regs src n
    set r2 := Function.update r1 dst1 (r1 dst1 + 1)
    set r3 := Function.update r2 dst2 (r2 dst2 + 1)
    have hb : BlockEval ((RegBlock.inc1 dst1).seq (.inc1 dst2)) ⟨0, Nat.zero_lt_succ _⟩ r1 r3 :=
      RegBlock.seq_eval (RegBlock.inc1_eval dst1 r1) (RegBlock.inc1_eval dst2 r2)
    have hsrc3 : r3 src = n := by simp [r3, r2, r1, h1, h2]
    have hrest := ih r3 hsrc3
    have heq :
        Function.update (Function.update (Function.update r3 dst1 (r3 dst1 + n))
          dst2 (r3 dst2 + n)) src 0 =
        Function.update (Function.update (Function.update regs dst1 (regs dst1 + (n + 1)))
          dst2 (regs dst2 + (n + 1))) src 0 := by
      funext i
      by_cases hs : i = src
      · subst hs; simp
      · by_cases hd2 : i = dst2
        · subst hd2
          simp [r3, r2, r1, h2.symm, h3.symm]
          omega
        · by_cases hd1 : i = dst1
          · subst hd1
            simp [r3, r2, r1, h1.symm, h3]
            omega
          · simp [r3, r2, r1, hs, hd1, hd2]
    rw [heq] at hrest
    exact RegBlock.whilePos_step src _ hn hb hrest

/-- Copies `src` into `dst` (preserving `src` and resetting `tmp` to `0`). -/
def copyReg {K : ℕ} (src dst tmp : Fin K) : RegBlock K :=
  (clearReg dst).seq ((clearReg tmp).seq ((moveAdd2 src dst tmp).seq (moveAdd tmp src)))

lemma copyReg_eval {K : ℕ} {src dst tmp : Fin K}
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp) (regs : Fin K → ℕ) :
    BlockEval (copyReg src dst tmp) ⟨0, Nat.zero_lt_succ _⟩ regs
      (Function.update (Function.update regs dst (regs src)) tmp 0) := by
  have he1 := clearReg_eval dst regs
  set r1 := Function.update regs dst 0
  have he2 := clearReg_eval tmp r1
  set r2 := Function.update r1 tmp 0
  have he3 := moveAdd2_eval h1 h2 h3 r2
  set r3 := Function.update (Function.update (Function.update r2 dst (r2 dst + r2 src))
    tmp (r2 tmp + r2 src)) src 0
  have he4 := moveAdd_eval h2.symm r3
  have hfin : Function.update (Function.update r3 src (r3 src + r3 tmp)) tmp 0 =
      Function.update (Function.update regs dst (regs src)) tmp 0 := by
    funext i
    by_cases ht : i = tmp
    · subst ht; simp
    · by_cases hs : i = src
      · subst hs; simp [r3, r2, r1, h1, h2, h2.symm, h3]
      · by_cases hd : i = dst
        · subst hd; simp [r3, r2, r1, h1, h1.symm, h2, h3]
        · simp [r3, r2, r1, ht, hs, hd]
  rw [hfin] at he4
  exact RegBlock.seq_eval he1 (RegBlock.seq_eval he2 (RegBlock.seq_eval he3 he4))

/-! ### 4. Kleene Primitive Recursive Basis `PR` and Compilation to `RegBlock` -/

inductive PR : (m : ℕ) → ((Fin m → ℕ) → ℕ) → Prop where
  | zero (m : ℕ) : PR m (fun _ => 0)
  | succ : PR 1 (fun v => v 0 + 1)
  | proj (m : ℕ) (i : Fin m) : PR m (fun v => v i)
  | comp {m k : ℕ} {g : (Fin k → ℕ) → ℕ} {hs : Fin k → (Fin m → ℕ) → ℕ} :
      PR k g → (∀ j, PR m (hs j)) → PR m (fun v => g (fun j => hs j v))
  | prec {m : ℕ} {g : (Fin m → ℕ) → ℕ} {h : (Fin (m + 2) → ℕ) → ℕ} :
      PR m g → PR (m + 2) h →
      PR (m + 1) (fun v =>
        Nat.rec (g (fun i => v i.succ))
          (fun n acc => h (Fin.cons n (Fin.cons acc (fun i => v i.succ))))
          (v 0))

/-- Canonical register specification: inputs in `0..m-1` preserved, output written to `m`,
    scratch `m+1..m+W` starts at `0` and is restored to `0`. -/
def BlockComputes {m : ℕ} (f : (Fin m → ℕ) → ℕ) (W : ℕ) (B : RegBlock (m + 1 + W)) : Prop :=
  ∀ (v : Fin m → ℕ) (regs : Fin (m + 1 + W) → ℕ),
    (∀ i : Fin m, regs ⟨i.1, by omega⟩ = v i) →
    (∀ k : Fin (1 + W), regs ⟨m + k.1, by omega⟩ = 0) →
    BlockEval B ⟨0, Nat.zero_lt_succ _⟩ regs
      (fun j =>
        if h : j.1 < m then v ⟨j.1, h⟩
        else if j.1 = m then f v
        else 0)

theorem PR.toBlock {m : ℕ} {f : (Fin m → ℕ) → ℕ} (hf : PR m f) :
    ∃ (W : ℕ) (B : RegBlock (m + 1 + W)), BlockComputes f W B := by
  induction hf with
  | zero m =>
    refine ⟨0, .noop, fun v regs hin hzero => ?_⟩
    have heq : regs = fun j => if h : j.1 < m then v ⟨j.1, h⟩ else if j.1 = m then 0 else 0 := by
      funext j
      by_cases h1 : j.1 < m
      · simp only [h1, ↓reduceDIte]; exact hin ⟨j.1, h1⟩
      · have hj : j = ⟨m, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hj]
        simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        simpa using hzero ⟨0, by omega⟩
    rw [← heq]
    exact RegBlock.noop_eval regs
  | succ =>
    let r0 : Fin (1 + 1 + 1) := ⟨0, by decide⟩
    let r1 : Fin (1 + 1 + 1) := ⟨1, by decide⟩
    let r2 : Fin (1 + 1 + 1) := ⟨2, by decide⟩
    refine ⟨1, (copyReg r0 r1 r2).seq (.inc1 r1), fun v regs hin _ => ?_⟩
    have hc := copyReg_eval (by decide : r0 ≠ r1) (by decide : r0 ≠ r2) (by decide : r1 ≠ r2) regs
    set r_mid := Function.update (Function.update regs r1 (regs r0)) r2 0
    have hi := RegBlock.inc1_eval r1 r_mid
    have hfin : Function.update r_mid r1 (r_mid r1 + 1) =
        fun j : Fin (1 + 1 + 1) =>
          if h : j.1 < 1 then v ⟨j.1, h⟩ else if j.1 = 1 then v 0 + 1 else 0 := by
      funext ⟨j, hj⟩
      have hv0 : regs ⟨0, by decide⟩ = v 0 := hin 0
      match j with
      | 0 => simp [r_mid, r0, r1, r2, Fin.ext_iff]; exact hv0
      | 1 => simp [r_mid, r0, r1, r2, Fin.ext_iff]; exact hv0
      | 2 => simp [r_mid, r0, r1, r2, Fin.ext_iff]
    rw [hfin] at hi
    exact RegBlock.seq_eval hc hi
  | proj m i =>
    let rsrc : Fin (m + 1 + 1) := ⟨i.1, by omega⟩
    let rdst : Fin (m + 1 + 1) := ⟨m, by omega⟩
    let rtmp : Fin (m + 1 + 1) := ⟨m + 1, by omega⟩
    refine ⟨1, copyReg rsrc rdst rtmp, fun v regs hin _ => ?_⟩
    have hne1 : rsrc ≠ rdst := by intro h; have := congrArg Fin.val h; dsimp [rsrc, rdst] at this; omega
    have hne2 : rsrc ≠ rtmp := by intro h; have := congrArg Fin.val h; dsimp [rsrc, rtmp] at this; omega
    have hne3 : rdst ≠ rtmp := by intro h; have := congrArg Fin.val h; dsimp [rdst, rtmp] at this; omega
    have hc := copyReg_eval hne1 hne2 hne3 regs
    have hfin : Function.update (Function.update regs rdst (regs rsrc)) rtmp 0 =
        fun j : Fin (m + 1 + 1) =>
          if h : j.1 < m then v ⟨j.1, h⟩ else if j.1 = m then v i else 0 := by
      funext j
      by_cases h1 : j.1 < m
      · have hne_t : j ≠ rtmp := by intro h; subst h; dsimp [rtmp] at h1; omega
        have hne_d : j ≠ rdst := by intro h; subst h; dsimp [rdst] at h1; omega
        simp only [h1, ↓reduceDIte, Function.update_of_ne hne_t, Function.update_of_ne hne_d]
        exact hin ⟨j.1, h1⟩
      · by_cases h2 : j.1 = m
        · have hj : j = rdst := Fin.ext h2
          subst hj
          simp only [Function.update_of_ne hne3, Function.update_self, rdst, lt_self_iff_false,
            ↓reduceDIte, ↓reduceIte]
          exact hin i
        · have hj : j = rtmp := Fin.ext (by dsimp [rtmp]; omega)
          subst hj
          simp [rtmp, h1]
    rw [hfin] at hc
    exact hc
  | @comp m k g hs _ _ ih_g ih_hs =>
    obtain ⟨Wg, Bg, hBg⟩ := ih_g
    choose Wh Bh hBh using ih_hs
    let Wmax : ℕ := Finset.univ.sup Wh
    let W : ℕ := k + (Wmax + Wg)
    let K : ℕ := m + 1 + W
    -- Register embeddings for `Bh j` and `Bg`
    let embH (j : Fin k) : Fin (m + 1 + Wh j) → Fin K := fun x =>
      if h1 : x.1 < m then ⟨x.1, by dsimp [K, W]; omega⟩
      else if h2 : x.1 = m then ⟨m + 1 + j.1, by dsimp [K, W]; omega⟩
      else ⟨m + 1 + k + (x.1 - (m + 1)), by
        have hle : Wh j ≤ Wmax := Finset.le_sup (f := Wh) (Finset.mem_univ j)
        dsimp [K, W]; omega⟩
    have hembH_inj : ∀ j : Fin k, Function.Injective (embH j) := by
      intro j x y hxy
      have hval := congrArg Fin.val hxy
      dsimp [embH] at hval
      split_ifs at hval <;> (dsimp at hval; apply Fin.ext; omega)
    let embG : Fin (k + 1 + Wg) → Fin K := fun x =>
      if h1 : x.1 < k then ⟨m + 1 + x.1, by dsimp [K, W]; omega⟩
      else if h2 : x.1 = k then ⟨m, by dsimp [K, W]; omega⟩
      else ⟨m + 1 + k + (x.1 - (k + 1)), by dsimp [K, W]; omega⟩
    have hembG_inj : Function.Injective embG := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      dsimp [embG] at hval
      split_ifs at hval <;> (dsimp at hval; apply Fin.ext; omega)
    let runH : RegBlock K := seqUpTo k (fun j => (Bh j).mapRegs (embH j))
    let runG : RegBlock K := Bg.mapRegs embG
    let clearH : RegBlock K := seqUpTo k (fun j => clearReg ⟨m + 1 + j.1, by dsimp [K, W]; omega⟩)
    refine ⟨W, runH.seq (runG.seq clearH), fun v regs hin hzero => ?_⟩
    -- Intermediate register states after computing `hs 0 .. hs (t - 1)`
    let stH (t : Fin (k + 1)) : Fin K → ℕ := fun x =>
      if h1 : x.1 < m then v ⟨x.1, h1⟩
      else if h2 : x.1 = m then 0
      else if h3 : x.1 < m + 1 + t.1 then hs ⟨x.1 - (m + 1), by have := t.2; omega⟩ v
      else 0
    have hstH0 : stH ⟨0, Nat.zero_lt_succ _⟩ = regs := by
      funext x
      by_cases h1 : x.1 < m
      · simp only [stH, h1, ↓reduceDIte]; exact (hin ⟨x.1, h1⟩).symm
      · have h0 := hzero ⟨x.1 - m, by dsimp [K, W] at x ⊢; omega⟩
        have hidx : (⟨m + (x.1 - m), by dsimp [K, W] at x ⊢; omega⟩ : Fin K) = x := by
          apply Fin.ext; dsimp; omega
        rw [hidx] at h0
        rw [h0]
        by_cases h2 : x.1 = m
        · simp [stH, h2]
        · have h3 : ¬ x.1 < m + 1 + 0 := by omega
          simp [stH, h1, h2, h3]
    have hrunH : BlockEval runH ⟨0, Nat.zero_lt_succ _⟩ regs (stH (Fin.last k)) := by
      rw [← hstH0]
      refine seqUpTo_eval k (fun j => (Bh j).mapRegs (embH j)) stH (fun j => ?_)
      let regsH : Fin (m + 1 + Wh j) → ℕ := fun x =>
        if h : x.1 < m then v ⟨x.1, h⟩ else 0
      have hbh := hBh j v regsH
        (fun i => by simp [regsH, i.2])
        (fun t => by have hnot : ¬ m + t.1 < m := (by omega); simp [regsH, hnot])
      have hmatch : ∀ x, stH j.castSucc (embH j x) = regsH x := by
        intro x
        by_cases h1 : x.1 < m
        · simp [embH, h1, stH, regsH]
        · by_cases h2 : x.1 = m
          · have ha : ¬ m + 1 + j.1 < m := by omega
            have hb : m + 1 + j.1 ≠ m := by omega
            simp [embH, h2, stH, ha, hb, regsH]
          · have ha : ¬ m + 1 + k + (x.1 - (m + 1)) < m := by omega
            have hb : m + 1 + k + (x.1 - (m + 1)) ≠ m := by omega
            have hc : ¬ m + 1 + k + (x.1 - (m + 1)) < m + 1 + j.1 := by omega
            simp [embH, h1, h2, stH, ha, hb, hc, regsH]
      obtain ⟨r', hm', hun, hev⟩ := RegBlock.mapRegs_eval (embH j) (hembH_inj j) (Bh j) hbh _ hmatch
      have hr'_eq : r' = stH j.succ := by
        funext y
        by_cases hy1 : y.1 < m
        · have hy : y = embH j ⟨y.1, by omega⟩ := by apply Fin.ext; simp [embH, hy1]
          nth_rw 1 [hy]; rw [hm']; simp [stH, hy1]
        · by_cases hy2 : y.1 = m + 1 + j.1
          · have hy : y = embH j ⟨m, by omega⟩ := by apply Fin.ext; simp [embH, hy2]
            nth_rw 1 [hy]; rw [hm']
            have hlt1 : ¬ y.1 < m := hy1
            have hne1 : y.1 ≠ m := by omega
            have hlt2 : y.1 < m + 1 + (j.1 + 1) := by omega
            have hsub : y.1 - (m + 1) = j.1 := by omega
            simp [stH, hlt1, hne1, hlt2, hsub]
          · by_cases hy3 : m + 1 + k ≤ y.1 ∧ y.1 < m + 1 + k + Wh j
            · have hy : y = embH j ⟨m + 1 + (y.1 - (m + 1 + k)), by omega⟩ := by
                apply Fin.ext
                have ha : ¬ m + 1 + (y.1 - (m + 1 + k)) < m := by omega
                have hb : m + 1 + (y.1 - (m + 1 + k)) ≠ m := by omega
                simp [embH, ha, hb]; omega
              nth_rw 1 [hy]; rw [hm']
              have hne_m : y.1 ≠ m := by omega
              have hlt_j : ¬ y.1 < m + 1 + (j.1 + 1) := by omega
              have ha : ¬ m + 1 + (y.1 - (m + 1 + k)) < m := by omega
              have hb : m + 1 + (y.1 - (m + 1 + k)) ≠ m := by omega
              simp [stH, hy1, hne_m, hlt_j, ha, hb]
            · have hnot : ∀ x, embH j x ≠ y := by
                intro x hxy
                have hval := congrArg Fin.val hxy
                dsimp [embH] at hval
                split_ifs at hval <;> (dsimp at hval; omega)
              rw [hun y hnot]
              dsimp [stH]
              by_cases hne_m : y.1 = m
              · simp [hne_m]
              · have hiff : y.1 < m + 1 + j.1 ↔ y.1 < m + 1 + (j.1 + 1) := by omega
                simp [hy1, hne_m, hiff]
      rw [hr'_eq] at hev
      exact hev
    -- Execute `Bg` on slots `m+1..m+k`, writing final result into register `m`
    let gVal : ℕ := g (fun j => hs j v)
    let stAfterG : Fin K → ℕ := fun x =>
      if h1 : x.1 < m then v ⟨x.1, h1⟩
      else if h2 : x.1 = m then gVal
      else if h3 : x.1 < m + 1 + k then hs ⟨x.1 - (m + 1), by omega⟩ v
      else 0
    have hrunG : BlockEval runG ⟨0, Nat.zero_lt_succ _⟩ (stH (Fin.last k)) stAfterG := by
      let regsG : Fin (k + 1 + Wg) → ℕ := fun x =>
        if h : x.1 < k then hs ⟨x.1, h⟩ v else 0
      have hbg := hBg (fun j => hs j v) regsG
        (fun j => by simp [regsG, j.2])
        (fun t => by have hnot : ¬ k + t.1 < k := (by omega); simp [regsG, hnot])
      have hmatch : ∀ x, stH (Fin.last k) (embG x) = regsG x := by
        intro x
        by_cases h1 : x.1 < k
        · have ha : ¬ m + 1 + x.1 < m := by omega
          have hb : m + 1 + x.1 ≠ m := by omega
          have hc : m + 1 + x.1 < m + 1 + k := by omega
          have hsub : m + 1 + x.1 - (m + 1) = x.1 := by omega
          simp [embG, h1, stH, ha, hb, hc, hsub, regsG]
        · by_cases h2 : x.1 = k
          · simp [embG, h2, stH, regsG]
          · have ha : ¬ m + 1 + k + (x.1 - (k + 1)) < m := by omega
            have hb : m + 1 + k + (x.1 - (k + 1)) ≠ m := by omega
            have hc : ¬ m + 1 + k + (x.1 - (k + 1)) < m + 1 + k := by omega
            simp [embG, h1, h2, stH, ha, hb, hc, regsG]
      obtain ⟨r', hm', hun, hev⟩ := RegBlock.mapRegs_eval embG hembG_inj Bg hbg _ hmatch
      have hr'_eq : r' = stAfterG := by
        funext y
        by_cases hy1 : y.1 < m
        · have hnot : ∀ x, embG x ≠ y := by
            intro x hxy; have hval := congrArg Fin.val hxy; dsimp [embG] at hval
            split_ifs at hval <;> (dsimp at hval; omega)
          rw [hun y hnot]; simp [stH, stAfterG, hy1]
        · by_cases hy2 : y.1 = m
          · have hy : y = embG ⟨k, by omega⟩ := by apply Fin.ext; simp [embG, hy2]
            nth_rw 1 [hy]; rw [hm']; simp [stAfterG, hy2, gVal]
          · by_cases hy3 : y.1 < m + 1 + k
            · have hy : y = embG ⟨y.1 - (m + 1), by omega⟩ := by
                apply Fin.ext
                have hlt : y.1 - (m + 1) < k := by omega
                simp [embG, hlt]; omega
              nth_rw 1 [hy]; rw [hm']
              have hlt : y.1 - (m + 1) < k := by omega
              simp [stAfterG, hy1, hy2, hy3, hlt]
            · by_cases hy4 : y.1 < m + 1 + k + Wg
              · have hy : y = embG ⟨k + 1 + (y.1 - (m + 1 + k)), by omega⟩ := by
                  apply Fin.ext
                  have ha : ¬ k + 1 + (y.1 - (m + 1 + k)) < k := by omega
                  have hb : k + 1 + (y.1 - (m + 1 + k)) ≠ k := by omega
                  simp [embG, ha, hb]; omega
                nth_rw 1 [hy]; rw [hm']
                have ha : ¬ k + 1 + (y.1 - (m + 1 + k)) < k := by omega
                have hb : k + 1 + (y.1 - (m + 1 + k)) ≠ k := by omega
                simp [stAfterG, hy1, hy2, hy3, ha, hb]
              · have hnot : ∀ x, embG x ≠ y := by
                  intro x hxy; have hval := congrArg Fin.val hxy; dsimp [embG] at hval
                  split_ifs at hval <;> (dsimp at hval; omega)
                rw [hun y hnot]; simp [stH, stAfterG, hy1, hy2, hy3]
      rw [hr'_eq] at hev
      exact hev
    -- Clear intermediate registers `m+1..m+k`
    let stC (t : Fin (k + 1)) : Fin K → ℕ := fun x =>
      if h1 : x.1 < m then v ⟨x.1, h1⟩
      else if x.1 = m then gVal
      else if h2 : m + 1 + t.1 ≤ x.1 ∧ x.1 < m + 1 + k then hs ⟨x.1 - (m + 1), by omega⟩ v
      else 0
    have hstC0 : stC ⟨0, Nat.zero_lt_succ _⟩ = stAfterG := by
      funext x
      by_cases h1 : x.1 < m
      · simp [stC, stAfterG, h1]
      · by_cases h2 : x.1 = m
        · simp [stC, stAfterG, h2]
        · have hge : m + 1 ≤ x.1 := by omega
          by_cases h3 : x.1 < m + 1 + k <;> simp [stC, stAfterG, h1, h2, hge, h3]
    have hstCk : stC (Fin.last k) =
        fun x => if h : x.1 < m then v ⟨x.1, h⟩ else if x.1 = m then gVal else 0 := by
      funext x
      by_cases h1 : x.1 < m
      · simp [stC, h1]
      · by_cases h2 : x.1 = m
        · simp [stC, h2]
        · have hnot : ¬ (m + 1 + k ≤ x.1 ∧ x.1 < m + 1 + k) := by omega
          simp [stC, h1, h2, hnot]
    have hclear : BlockEval clearH ⟨0, Nat.zero_lt_succ _⟩ stAfterG
        (fun x => if h : x.1 < m then v ⟨x.1, h⟩ else if x.1 = m then gVal else 0) := by
      rw [← hstC0, ← hstCk]
      refine seqUpTo_eval k (fun j => clearReg ⟨m + 1 + j.1, by dsimp [K, W]; omega⟩) stC (fun j => ?_)
      have hupd : Function.update (stC j.castSucc) ⟨m + 1 + j.1, by dsimp [K, W]; omega⟩ 0 = stC j.succ := by
        funext x
        by_cases hjeq : x = ⟨m + 1 + j.1, by dsimp [K, W]; omega⟩
        · subst hjeq
          have ha : ¬ m + 1 + j.1 < m := by omega
          have hb : m + 1 + j.1 ≠ m := by omega
          simp [stC, ha, hb]
        · rw [Function.update_of_ne hjeq]
          have hvalne : x.1 ≠ m + 1 + j.1 := fun h => hjeq (Fin.ext h)
          dsimp [stC]
          by_cases h1 : x.1 < m
          · simp [h1]
          · by_cases h2 : x.1 = m
            · simp [h2]
            · have hiff : (m + 1 + j.1 ≤ x.1 ∧ x.1 < m + 1 + k) ↔
                  (m + 1 + (j.1 + 1) ≤ x.1 ∧ x.1 < m + 1 + k) := by omega
              simp [h1, h2, hiff]
      rw [← hupd]
      exact clearReg_eval ⟨m + 1 + j.1, by dsimp [K, W]; omega⟩ (stC j.castSucc)
    exact RegBlock.seq_eval hrunH (RegBlock.seq_eval hrunG hclear)
  | @prec m g h _ _ ih_g ih_h =>
    obtain ⟨Wg, Bg, hBg⟩ := ih_g
    obtain ⟨Wh, Bh, hBh⟩ := ih_h
    let W : ℕ := 4 + (Wg + Wh)
    let K : ℕ := (m + 1) + 1 + W
    -- Named register indices:
    -- 0 : n = v 0, 1..m : u = v ∘ Fin.succ, m+1 : acc, m+2 : ctr, m+3 : idx, m+4 : res, m+5 : tmp,
    -- m+6..m+5+Wsub : shared scratch.
    let rN   : Fin K := ⟨0, by dsimp [K, W]; omega⟩
    let rAcc : Fin K := ⟨m + 1, by dsimp [K, W]; omega⟩
    let rCtr : Fin K := ⟨m + 2, by dsimp [K, W]; omega⟩
    let rIdx : Fin K := ⟨m + 3, by dsimp [K, W]; omega⟩
    let rRes : Fin K := ⟨m + 4, by dsimp [K, W]; omega⟩
    let rTmp : Fin K := ⟨m + 5, by dsimp [K, W]; omega⟩
    let embG : Fin (m + 1 + Wg) → Fin K := fun x =>
      if h1 : x.1 < m then ⟨1 + x.1, by dsimp [K, W]; omega⟩
      else if h2 : x.1 = m then rAcc
      else ⟨m + 6 + (x.1 - (m + 1)), by dsimp [K, W]; omega⟩
    have hembG_inj : Function.Injective embG := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      dsimp [embG, rAcc] at hval
      split_ifs at hval <;> (dsimp at hval; apply Fin.ext; omega)
    let embH : Fin ((m + 2) + 1 + Wh) → Fin K := fun x =>
      if h0 : x.1 = 0 then rIdx
      else if h1 : x.1 = 1 then rAcc
      else if h2 : x.1 < m + 2 then ⟨x.1 - 1, by dsimp [K, W]; omega⟩
      else if h3 : x.1 = m + 2 then rRes
      else ⟨m + 6 + (x.1 - (m + 3)), by dsimp [K, W]; omega⟩
    have hembH_inj : Function.Injective embH := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      dsimp [embH, rIdx, rAcc, rRes] at hval
      split_ifs at hval <;> (dsimp at hval; apply Fin.ext; omega)
    let stepBody : RegBlock K :=
      (Bh.mapRegs embH).seq
        ((clearReg rAcc).seq ((moveAdd rRes rAcc).seq (.inc1 rIdx)))
    let prog : RegBlock K :=
      (Bg.mapRegs embG).seq
        ((copyReg rN rCtr rTmp).seq
          ((RegBlock.whilePos rCtr stepBody).seq (clearReg rIdx)))
    refine ⟨W, prog, fun v regs hin hzero => ?_⟩
    let u : Fin m → ℕ := fun i => v i.succ
    let recVal (t : ℕ) : ℕ :=
      Nat.rec (g u) (fun n acc => h (Fin.cons n (Fin.cons acc u))) t
    let mkState (accVal ctrVal idxVal : ℕ) : Fin K → ℕ := fun x =>
      if hx : x.1 < m + 1 then v ⟨x.1, hx⟩
      else if x.1 = m + 1 then accVal
      else if x.1 = m + 2 then ctrVal
      else if x.1 = m + 3 then idxVal
      else 0
    -- Step 1: Run `Bg` to compute `g u` into `rAcc`.
    have hstepG : BlockEval (Bg.mapRegs embG) ⟨0, Nat.zero_lt_succ _⟩ regs
        (mkState (g u) 0 0) := by
      let regsG : Fin (m + 1 + Wg) → ℕ := fun x => if hx : x.1 < m then u ⟨x.1, hx⟩ else 0
      have hbg := hBg u regsG
        (fun i => by simp [regsG, i.2])
        (fun t => by have hnot : ¬ m + t.1 < m := (by omega); simp [regsG, hnot])
      have hmatch : ∀ x, regs (embG x) = regsG x := by
        intro x
        by_cases h1 : x.1 < m
        · have hin' := hin ⟨1 + x.1, by omega⟩
          simp only [embG, h1, regsG, ↓reduceDIte, u]
          rw [hin']
          congr 1; apply Fin.ext; simp; omega
        · by_cases h2 : x.1 = m
          · have hz := hzero ⟨0, by dsimp [W]; omega⟩
            simp only [embG, h2, rAcc, regsG, ↓reduceDIte]
            simpa [Fin.ext_iff] using hz
          · have hz := hzero ⟨5 + (x.1 - (m + 1)), by dsimp [W]; omega⟩
            simp only [embG, h1, h2, regsG, ↓reduceDIte]
            have hidx : (⟨m + 1 + (5 + (x.1 - (m + 1))), by dsimp [K, W]; omega⟩ : Fin K) =
                ⟨m + 6 + (x.1 - (m + 1)), by dsimp [K, W]; omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [← hidx]; exact hz
      obtain ⟨r', hm', hun, hev⟩ := RegBlock.mapRegs_eval embG hembG_inj Bg hbg regs hmatch
      have hr'_eq : r' = mkState (g u) 0 0 := by
        funext y
        by_cases hy0 : y.1 = 0
        · have hnot : ∀ x, embG x ≠ y := by
            intro x hxy; have hval := congrArg Fin.val hxy; dsimp [embG, rAcc] at hval
            split_ifs at hval <;> (dsimp at hval; omega)
          rw [hun y hnot]
          have hlt : y.1 < m + 1 := by omega
          simp only [mkState, hlt, ↓reduceDIte]
          exact hin ⟨y.1, hlt⟩
        · by_cases hy1 : y.1 < m + 1
          · have hy : y = embG ⟨y.1 - 1, by omega⟩ := by
              apply Fin.ext
              have hlt : y.1 - 1 < m := by omega
              simp [embG, hlt]; omega
            nth_rw 1 [hy]; rw [hm']
            have hlt : y.1 - 1 < m := by omega
            simp only [hlt, ↓reduceDIte, mkState, hy1, u]
            congr 1; apply Fin.ext; simp; omega
          · by_cases hy2 : y.1 = m + 1
            · have hy : y = embG ⟨m, by omega⟩ := by apply Fin.ext; simp [embG, rAcc, hy2]
              nth_rw 1 [hy]; rw [hm']; simp [mkState, hy2]
            · by_cases hy3 : m + 6 ≤ y.1 ∧ y.1 < m + 6 + Wg
              · have hy : y = embG ⟨m + 1 + (y.1 - (m + 6)), by omega⟩ := by
                  apply Fin.ext
                  have ha : ¬ m + 1 + (y.1 - (m + 6)) < m := by omega
                  have hb : m + 1 + (y.1 - (m + 6)) ≠ m := by omega
                  simp [embG, ha, hb]; omega
                nth_rw 1 [hy]; rw [hm']
                have ha : ¬ m + 1 + (y.1 - (m + 6)) < m := by omega
                have hb : m + 1 + (y.1 - (m + 6)) ≠ m := by omega
                have hc : y.1 ≠ m + 2 := by omega
                have hd : y.1 ≠ m + 3 := by omega
                simp only [ha, ↓reduceDIte, hb, ↓reduceIte, mkState, hy1, hy2, hc, hd]
              · have hnot : ∀ x, embG x ≠ y := by
                  intro x hxy; have hval := congrArg Fin.val hxy; dsimp [embG, rAcc] at hval
                  split_ifs at hval <;> (dsimp at hval; omega)
                rw [hun y hnot]
                have hz := hzero ⟨y.1 - (m + 1), by dsimp [K, W] at y ⊢; omega⟩
                have hidx : (⟨m + 1 + (y.1 - (m + 1)), by dsimp [K, W] at y ⊢; omega⟩ : Fin K) = y := by
                  apply Fin.ext; dsimp; omega
                rw [hidx] at hz; rw [hz]
                dsimp [mkState]; split_ifs <;> rfl
      rw [hr'_eq] at hev
      exact hev
    -- Step 2: Copy `rN` (`v 0`) into `rCtr` using `rTmp`.
    have hstepCopy : BlockEval (copyReg rN rCtr rTmp) ⟨0, Nat.zero_lt_succ _⟩
        (mkState (g u) 0 0) (mkState (g u) (v 0) 0) := by
      have hne1 : rN ≠ rCtr := by intro e; have := congrArg Fin.val e; dsimp [rN, rCtr] at this; omega
      have hne2 : rN ≠ rTmp := by intro e; have := congrArg Fin.val e; dsimp [rN, rTmp] at this; omega
      have hne3 : rCtr ≠ rTmp := by intro e; have := congrArg Fin.val e; dsimp [rCtr, rTmp] at this; omega
      have hc := copyReg_eval hne1 hne2 hne3 (mkState (g u) 0 0)
      have heq : Function.update (Function.update (mkState (g u) 0 0) rCtr (mkState (g u) 0 0 rN)) rTmp 0 =
          mkState (g u) (v 0) 0 := by
        funext x
        have hrN : mkState (g u) 0 0 rN = v 0 := by
          simp [mkState, rN]
        by_cases ht : x = rTmp
        · subst ht
          have h1 : ¬ m + 5 < m + 1 := by omega
          have h2 : m + 5 ≠ m + 1 := by omega
          have h3 : m + 5 ≠ m + 2 := by omega
          have h4 : m + 5 ≠ m + 3 := by omega
          simp only [Function.update_self, mkState, rTmp, h1, ↓reduceDIte, h2, h3, h4, ↓reduceIte]
        · rw [Function.update_of_ne ht]
          by_cases hc' : x = rCtr
          · subst hc'
            have h1 : ¬ m + 2 < m + 1 := by omega
            have h2 : m + 2 ≠ m + 1 := by omega
            simp only [Function.update_self, hrN, mkState, rCtr, h1, ↓reduceDIte, h2, ↓reduceIte]
          · rw [Function.update_of_ne hc']
            have hne_c : x.1 ≠ m + 2 := fun e => hc' (Fin.ext e)
            dsimp [mkState]; split_ifs <;> rfl
      rw [heq] at hc
      exact hc
    -- Step 3: Loop `whilePos rCtr stepBody`.
    have hloop : ∀ k t,
        BlockEval (RegBlock.whilePos rCtr stepBody) ⟨0, Nat.zero_lt_succ _⟩
          (mkState (recVal t) k t) (mkState (recVal (t + k)) 0 (t + k)) := by
      intro k
      induction k with
      | zero =>
        intro t
        have hz : mkState (recVal t) 0 t rCtr = 0 := by
          have h1 : ¬ m + 2 < m + 1 := by omega
          have h2 : m + 2 ≠ m + 1 := by omega
          simp only [mkState, rCtr, h1, ↓reduceDIte, h2, ↓reduceIte]
        simpa using RegBlock.whilePos_zero rCtr stepBody hz
      | succ k ih =>
        intro t
        have hpos : mkState (recVal t) (k + 1) t rCtr = k + 1 := by
          have h1 : ¬ m + 2 < m + 1 := by omega
          have h2 : m + 2 ≠ m + 1 := by omega
          simp only [mkState, rCtr, h1, ↓reduceDIte, h2, ↓reduceIte]
        have hdec_eq : Function.update (mkState (recVal t) (k + 1) t) rCtr k =
            mkState (recVal t) k t := by
          funext x
          by_cases hx : x = rCtr
          · subst hx
            have h1 : ¬ m + 2 < m + 1 := by omega
            have h2 : m + 2 ≠ m + 1 := by omega
            simp only [Function.update_self, mkState, rCtr, h1, ↓reduceDIte, h2, ↓reduceIte]
          · rw [Function.update_of_ne hx]
            have hne_c : x.1 ≠ m + 2 := fun e => hx (Fin.ext e)
            dsimp [mkState]; split_ifs <;> rfl
        -- Execute one iteration of `stepBody` on `mkState (recVal t) k t`
        let hArg : Fin (m + 2) → ℕ := Fin.cons t (Fin.cons (recVal t) u)
        let regsH : Fin ((m + 2) + 1 + Wh) → ℕ := fun x =>
          if hx : x.1 < m + 2 then hArg ⟨x.1, hx⟩ else 0
        have hbh := hBh hArg regsH
          (fun i => by simp [regsH, i.2])
          (fun s => by have hnot : ¬ (m + 2) + s.1 < m + 2 := (by omega); simp [regsH, hnot])
        have hmatchH : ∀ x, mkState (recVal t) k t (embH x) = regsH x := by
          intro x
          by_cases h0 : x.1 = 0
          · have hlt : x.1 < m + 2 := by omega
            have hidx : (⟨x.1, hlt⟩ : Fin (m + 2)) = 0 := Fin.ext h0
            have ha : ¬ m + 3 < m + 1 := by omega
            have hb : m + 3 ≠ m + 1 := by omega
            have hc : m + 3 ≠ m + 2 := by omega
            simp only [embH, h0, ↓reduceDIte, rIdx, mkState, ha, hb, hc, ↓reduceIte, regsH]
            change t = hArg ⟨0, _⟩; rfl
          · by_cases h1 : x.1 = 1
            · have he : embH x = rAcc := by dsimp only [embH]; simp only [h0, ↓reduceDIte]; simp only [h1, ↓reduceDIte]
              rw [he]
              have hlt : x.1 < m + 2 := by omega
              have hx : (⟨x.1, hlt⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := Fin.ext h1
              have ha : ¬ m + 1 < m + 1 := lt_irrefl _
              simp only [mkState, rAcc, ha, ↓reduceDIte, ↓reduceIte, regsH, hlt, hx, hArg, Fin.cons_succ, Fin.cons_zero]
            · by_cases h2 : x.1 < m + 2
              · have hlt_m1 : x.1 - 1 < m + 1 := by omega
                have hidx : (⟨x.1, h2⟩ : Fin (m + 2)) =
                    ((⟨x.1 - 2, by omega⟩ : Fin m).succ).succ := by
                  apply Fin.ext; simp; omega
                simp only [embH, h0, h1, h2, ↓reduceDIte, mkState, hlt_m1,
                  regsH, hidx, hArg, Fin.cons_succ, u]
                congr 1; apply Fin.ext; simp; omega
              · by_cases h3 : x.1 = m + 2
                · have he : embH x = rRes := by
                    dsimp only [embH]; simp only [h0, h1, h2, ↓reduceDIte]; simp only [h3, ↓reduceDIte]
                  rw [he]
                  have ha : ¬ m + 4 < m + 1 := by omega
                  have hb : m + 4 ≠ m + 1 := by omega
                  have hc : m + 4 ≠ m + 2 := by omega
                  have hd : m + 4 ≠ m + 3 := by omega
                  simp only [mkState, rRes, ha, ↓reduceDIte, hb, hc, hd, ↓reduceIte, regsH, h2]
                · have he : embH x = ⟨m + 6 + (x.1 - (m + 3)), by dsimp [K, W]; omega⟩ := by
                    dsimp only [embH]; simp only [h0, h1, h2, h3, ↓reduceDIte]
                  rw [he]
                  have ha : ¬ m + 6 + (x.1 - (m + 3)) < m + 1 := by omega
                  have hb : m + 6 + (x.1 - (m + 3)) ≠ m + 1 := by omega
                  have hc : m + 6 + (x.1 - (m + 3)) ≠ m + 2 := by omega
                  have hd : m + 6 + (x.1 - (m + 3)) ≠ m + 3 := by omega
                  simp only [mkState, ha, ↓reduceDIte, hb, hc, hd, ↓reduceIte, regsH, h2]
        obtain ⟨r1, hm1, hun1, hevH⟩ :=
          RegBlock.mapRegs_eval embH hembH_inj Bh hbh (mkState (recVal t) k t) hmatchH
        have hr1_eq : r1 = Function.update (mkState (recVal t) k t) rRes (h hArg) := by
          funext y
          by_cases hy0 : y.1 = 0
          · have hnot : ∀ x, embH x ≠ y := by
              intro x hxy; have hval := congrArg Fin.val hxy
              dsimp [embH, rIdx, rAcc, rRes] at hval; split_ifs at hval <;> (dsimp at hval; omega)
            rw [hun1 y hnot]
            have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy0; omega
            rw [Function.update_of_ne hne]
          · by_cases hy1 : y.1 < m + 1
            · have hy : y = embH ⟨y.1 + 1, by omega⟩ := by
                apply Fin.ext
                have ha : y.1 + 1 ≠ 0 := by omega
                have hb : y.1 + 1 ≠ 1 := by omega
                have hc : y.1 + 1 < m + 2 := by omega
                simp only [embH, ha, hb, hc, ↓reduceDIte]; omega
              nth_rw 1 [hy]; rw [hm1]
              have hc : y.1 + 1 < m + 2 := by omega
              have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy1; omega
              have hidx : (⟨y.1 + 1, hc⟩ : Fin (m + 2)) =
                  ((⟨y.1 - 1, by omega⟩ : Fin m).succ).succ := by
                apply Fin.ext; simp; omega
              simp only [hc, ↓reduceDIte, hidx, hArg, Fin.cons_succ, u,
                Function.update_of_ne hne, mkState, hy1]
              congr 1; apply Fin.ext; simp; omega
            · by_cases hy2 : y.1 = m + 1
              · have hy : y = embH ⟨1, by omega⟩ := by
                  apply Fin.ext; simp only [embH, Nat.one_ne_zero, ↓reduceDIte, rAcc, hy2]
                nth_rw 1 [hy]; rw [hm1]
                have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy2; omega
                rw [Function.update_of_ne hne]
                dsimp only [mkState]
                have h1lt : (1 : ℕ) < m + 2 := by omega
                have h1eq : (⟨1, h1lt⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
                simp only [hy1, ↓reduceDIte]
                simp only [hy2, ↓reduceIte, h1lt, ↓reduceDIte, h1eq, hArg, Fin.cons_succ, Fin.cons_zero]
              · by_cases hy3 : y.1 = m + 2
                · have hnot : ∀ x, embH x ≠ y := by
                    intro x hxy; have hval := congrArg Fin.val hxy
                    dsimp [embH, rIdx, rAcc, rRes] at hval; split_ifs at hval <;> (dsimp at hval; omega)
                  rw [hun1 y hnot]
                  have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy3; omega
                  rw [Function.update_of_ne hne]
                · by_cases hy4 : y.1 = m + 3
                  · have hy : y = embH ⟨0, by omega⟩ := by
                      apply Fin.ext; simp only [embH, ↓reduceDIte, rIdx, hy4]
                    nth_rw 1 [hy]; rw [hm1]
                    have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy4; omega
                    rw [Function.update_of_ne hne]
                    dsimp only [mkState]
                    have h0lt : (0 : ℕ) < m + 2 := by omega
                    have h0eq : (⟨0, h0lt⟩ : Fin (m + 2)) = 0 := rfl
                    simp only [hy1, ↓reduceDIte, hy2, hy3, ↓reduceIte]
                    simp only [hy4, ↓reduceIte, h0lt, ↓reduceDIte, h0eq, hArg, Fin.cons_zero]
                  · by_cases hy5 : y.1 = m + 4
                    · have hy : y = embH ⟨m + 2, by omega⟩ := by
                        apply Fin.ext
                        have ha : m + 2 ≠ 0 := by omega
                        have hb : m + 2 ≠ 1 := by omega
                        simp only [embH, ha, hb, lt_self_iff_false, ↓reduceDIte, rRes, hy5]
                      have hyr : y = rRes := Fin.ext hy5
                      nth_rw 1 [hy]; rw [hm1, hyr, Function.update_self]
                      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
                    · by_cases hy6 : m + 6 ≤ y.1 ∧ y.1 < m + 6 + Wh
                      · have hy : y = embH ⟨m + 3 + (y.1 - (m + 6)), by omega⟩ := by
                          apply Fin.ext
                          have ha : m + 3 + (y.1 - (m + 6)) ≠ 0 := by omega
                          have hb : m + 3 + (y.1 - (m + 6)) ≠ 1 := by omega
                          have hc : ¬ m + 3 + (y.1 - (m + 6)) < m + 2 := by omega
                          have hd : m + 3 + (y.1 - (m + 6)) ≠ m + 2 := by omega
                          simp only [embH, ha, hb, hc, hd, ↓reduceDIte]; omega
                        nth_rw 1 [hy]; rw [hm1]
                        have hc : ¬ m + 3 + (y.1 - (m + 6)) < m + 2 := by omega
                        have hd : m + 3 + (y.1 - (m + 6)) ≠ m + 2 := by omega
                        have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy6; omega
                        simp only [hc, ↓reduceDIte, hd, ↓reduceIte, Function.update_of_ne hne,
                          mkState, hy1, hy2, hy3, hy4]
                      · have hnot : ∀ x, embH x ≠ y := by
                          intro x hxy; have hval := congrArg Fin.val hxy
                          dsimp [embH, rIdx, rAcc, rRes] at hval; split_ifs at hval <;> (dsimp at hval; omega)
                        rw [hun1 y hnot]
                        have hne : y ≠ rRes := by intro e; subst e; dsimp [rRes] at hy5; omega
                        rw [Function.update_of_ne hne]
        rw [hr1_eq] at hevH
        have hclr := clearReg_eval rAcc (Function.update (mkState (recVal t) k t) rRes (h hArg))
        have hne_ra : rRes ≠ rAcc := by intro e; have := congrArg Fin.val e; dsimp [rRes, rAcc] at this; omega
        have hmov := moveAdd_eval hne_ra
          (Function.update (Function.update (mkState (recVal t) k t) rRes (h hArg)) rAcc 0)
        set r3 := Function.update
          (Function.update
            (Function.update (Function.update (mkState (recVal t) k t) rRes (h hArg)) rAcc 0)
            rAcc
            ((Function.update (Function.update (mkState (recVal t) k t) rRes (h hArg)) rAcc 0) rAcc +
             (Function.update (Function.update (mkState (recVal t) k t) rRes (h hArg)) rAcc 0) rRes))
          rRes 0
        have hinc := RegBlock.inc1_eval rIdx r3
        have hr4_eq : Function.update r3 rIdx (r3 rIdx + 1) =
            mkState (recVal (t + 1)) k (t + 1) := by
          funext x
          have hne_ri : rIdx ≠ rRes := by intro e; have := congrArg Fin.val e; dsimp [rIdx, rRes] at this; omega
          have hne_ai : rIdx ≠ rAcc := by intro e; have := congrArg Fin.val e; dsimp [rIdx, rAcc] at this; omega
          by_cases hx1 : x = rIdx
          · subst hx1
            have ha : ¬ m + 3 < m + 1 := by omega
            have hb : m + 3 ≠ m + 1 := by omega
            have hc : m + 3 ≠ m + 2 := by omega
            simp only [Function.update_self, r3, Function.update_of_ne hne_ri,
              Function.update_of_ne hne_ai, mkState, rIdx, ha, ↓reduceDIte, hb, hc, ↓reduceIte]
          · rw [Function.update_of_ne hx1]
            by_cases hx2 : x = rRes
            · subst hx2
              have ha : ¬ m + 4 < m + 1 := by omega
              have hb : m + 4 ≠ m + 1 := by omega
              have hc : m + 4 ≠ m + 2 := by omega
              have hd : m + 4 ≠ m + 3 := by omega
              simp only [r3, Function.update_self, mkState, rRes, ha, ↓reduceDIte, hb, hc, hd, ↓reduceIte]
            · by_cases hx3 : x = rAcc
              · subst hx3
                have ha : ¬ m + 1 < m + 1 := by omega
                have hrec : recVal (t + 1) = h hArg := rfl
                simp only [r3, Function.update_of_ne hne_ra.symm, Function.update_self,
                  Function.update_of_ne hne_ra, zero_add, mkState, rAcc, ha, ↓reduceDIte, ↓reduceIte, hrec]
              · have h1 : x.1 ≠ m + 1 := fun e => hx3 (Fin.ext e)
                have h3 : x.1 ≠ m + 3 := fun e => hx1 (Fin.ext e)
                simp [r3, hx2, hx3, mkState, h1, h3]
        rw [hr4_eq] at hinc
        have hbody : BlockEval stepBody ⟨0, Nat.zero_lt_succ _⟩
            (mkState (recVal t) k t) (mkState (recVal (t + 1)) k (t + 1)) :=
          RegBlock.seq_eval hevH (RegBlock.seq_eval hclr (RegBlock.seq_eval hmov hinc))
        have hrest := ih (t + 1)
        have hadd : t + 1 + k = t + (k + 1) := by omega
        rw [hadd] at hrest
        rw [← hdec_eq] at hbody
        exact RegBlock.whilePos_step rCtr stepBody hpos hbody hrest
    -- Step 4: Clear `rIdx`.
    have hloop0 : BlockEval (RegBlock.whilePos rCtr stepBody) ⟨0, Nat.zero_lt_succ _⟩
        (mkState (g u) (v 0) 0) (mkState (recVal (v 0)) 0 (v 0)) := by
      simpa [recVal] using hloop (v 0) 0
    have hclearIdx := clearReg_eval rIdx (mkState (recVal (v 0)) 0 (v 0))
    have hfin : Function.update (mkState (recVal (v 0)) 0 (v 0)) rIdx 0 =
        fun j : Fin K =>
          if hj : j.1 < m + 1 then v ⟨j.1, hj⟩
          else if j.1 = m + 1 then recVal (v 0)
          else 0 := by
      funext x
      by_cases hx : x = rIdx
      · subst hx
        have ha : ¬ m + 3 < m + 1 := by omega
        have hb : m + 3 ≠ m + 1 := by omega
        simp only [Function.update_self, rIdx, ha, ↓reduceDIte, hb, ↓reduceIte]
      · rw [Function.update_of_ne hx]
        have hne : x.1 ≠ m + 3 := fun e => hx (Fin.ext e)
        dsimp [mkState]
        by_cases h1 : x.1 < m + 1
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : x.1 = m + 1
          · simp only [h2, ↓reduceIte]
          · by_cases h3 : x.1 = m + 2
            · simp only [h3, ↓reduceIte]
            · simp only [h1, h2, h3, hne, ↓reduceDIte, ↓reduceIte]
    rw [hfin] at hclearIdx
    exact RegBlock.seq_eval hstepG
      (RegBlock.seq_eval hstepCopy (RegBlock.seq_eval hloop0 hclearIdx))

/-- Canonical 7-tuple input vector matching `initQueryRegs`. -/
def queryVec (pNum pDen rNum rDen tNum tDen prec : ℕ) : Fin 7 → ℕ :=
  initQueryRegs 7 pNum pDen rNum rDen tNum tDen prec

/-- **Bridge Theorem (`PR 7` → `TuringMachine`).**
Every 7-argument primitive recursive function `f` compiles to a frozen binary `TuringMachine`
outputting `decide (f (queryVec ...) ≠ 0)` on every query encoding. -/
theorem pr7_to_turingMachine {f : (Fin 7 → ℕ) → ℕ} (hf : PR 7 f) :
    ∃ T : TuringMachine,
      ∀ (pNum pDen rNum rDen tNum tDen prec : ℕ),
        tmOutputs T (encodeQuery pNum pDen rNum rDen tNum tDen prec)
          (decide (f (queryVec pNum pDen rNum rDen tNum tDen prec) ≠ 0)) := by
  obtain ⟨W, B, hB⟩ := hf.toBlock
  let outReg : Fin (7 + 1 + W) := ⟨7, by omega⟩
  let P : RegProg (7 + 1 + W) := B.toProg outReg
  obtain ⟨T, hT⟩ := regProg_to_turingMachine P (by omega)
  refine ⟨T, fun pNum pDen rNum rDen tNum tDen prec => ?_⟩
  let v := queryVec pNum pDen rNum rDen tNum tDen prec
  let regs0 := initQueryRegs (7 + 1 + W) pNum pDen rNum rDen tNum tDen prec
  have hin : ∀ i : Fin 7, regs0 ⟨i.1, by omega⟩ = v i := by
    intro ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  have hzero : ∀ k : Fin (1 + W), regs0 ⟨7 + k.1, by omega⟩ = 0 := by
    intro ⟨k, hk⟩
    have h7 : 7 + k = k + 7 := Nat.add_comm 7 k
    simp [regs0, initQueryRegs, h7]
  have hev := hB v regs0 hin hzero
  have hhalts := B.toProg_halts outReg hev
  have hout : (if h : outReg.1 < 7 then v ⟨outReg.1, h⟩ else if outReg.1 = 7 then f v else 0) = f v := by
    simp [outReg]
  rw [hout] at hhalts
  exact hT pNum pDen rNum rDen tNum tDen prec (decide (f v ≠ 0)) hhalts

/-! ### 5. Primitive Recursive Closure Library -/

lemma PR.of_eq {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (h : ∀ v, f v = g v) :
    PR m g := by
  have hfg : f = g := funext h
  exact hfg ▸ hf

lemma PR.const (m : ℕ) : ∀ c : ℕ, PR m (fun _ => c)
  | 0 => PR.zero m
  | c + 1 =>
    (PR.comp (hs := fun _ : Fin 1 => fun _ : Fin m → ℕ => c) PR.succ
      (fun _ => PR.const m c)).of_eq (fun _ => rfl)

lemma PR.comp1 {m : ℕ} {g : ℕ → ℕ} {h : (Fin m → ℕ) → ℕ}
    (hg : PR 1 (fun v => g (v 0))) (hh : PR m h) :
    PR m (fun v => g (h v)) :=
  (PR.comp (hs := fun _ : Fin 1 => h) hg (fun _ => hh)).of_eq (fun _ => rfl)

lemma PR.comp2 {m : ℕ} {g : ℕ → ℕ → ℕ} {h₁ h₂ : (Fin m → ℕ) → ℕ}
    (hg : PR 2 (fun v => g (v 0) (v 1))) (hh₁ : PR m h₁) (hh₂ : PR m h₂) :
    PR m (fun v => g (h₁ v) (h₂ v)) := by
  let hs : Fin 2 → (Fin m → ℕ) → ℕ := ![h₁, h₂]
  have hhs : ∀ j : Fin 2, PR m (hs j) := fun j => by
    fin_cases j <;> assumption
  exact (PR.comp hg hhs).of_eq (fun _ => rfl)

lemma PR.comp3 {m : ℕ} {g : ℕ → ℕ → ℕ → ℕ} {h₁ h₂ h₃ : (Fin m → ℕ) → ℕ}
    (hg : PR 3 (fun v => g (v 0) (v 1) (v 2)))
    (hh₁ : PR m h₁) (hh₂ : PR m h₂) (hh₃ : PR m h₃) :
    PR m (fun v => g (h₁ v) (h₂ v) (h₃ v)) := by
  let hs : Fin 3 → (Fin m → ℕ) → ℕ := ![h₁, h₂, h₃]
  have hhs : ∀ j : Fin 3, PR m (hs j) := fun j => by
    fin_cases j <;> assumption
  exact (PR.comp hg hhs).of_eq (fun _ => rfl)

lemma PR.comp4 {m : ℕ} {g : ℕ → ℕ → ℕ → ℕ → ℕ} {h₁ h₂ h₃ h₄ : (Fin m → ℕ) → ℕ}
    (hg : PR 4 (fun v => g (v 0) (v 1) (v 2) (v 3)))
    (hh₁ : PR m h₁) (hh₂ : PR m h₂) (hh₃ : PR m h₃) (hh₄ : PR m h₄) :
    PR m (fun v => g (h₁ v) (h₂ v) (h₃ v) (h₄ v)) := by
  let hs : Fin 4 → (Fin m → ℕ) → ℕ := ![h₁, h₂, h₃, h₄]
  have hhs : ∀ j : Fin 4, PR m (hs j) := fun j => by
    fin_cases j <;> assumption
  exact (PR.comp hg hhs).of_eq (fun _ => rfl)

lemma PR.comp5 {m : ℕ} {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {h₁ h₂ h₃ h₄ h₅ : (Fin m → ℕ) → ℕ}
    (hg : PR 5 (fun v => g (v 0) (v 1) (v 2) (v 3) (v 4)))
    (hh₁ : PR m h₁) (hh₂ : PR m h₂) (hh₃ : PR m h₃) (hh₄ : PR m h₄) (hh₅ : PR m h₅) :
    PR m (fun v => g (h₁ v) (h₂ v) (h₃ v) (h₄ v) (h₅ v)) := by
  let hs : Fin 5 → (Fin m → ℕ) → ℕ := ![h₁, h₂, h₃, h₄, h₅]
  have hhs : ∀ j : Fin 5, PR m (hs j) := fun j => by
    fin_cases j <;> assumption
  exact (PR.comp hg hhs).of_eq (fun _ => rfl)

lemma PR.natRec {m : ℕ} {g : (Fin m → ℕ) → ℕ} {h : (Fin (m + 2) → ℕ) → ℕ}
    {b : (Fin m → ℕ) → ℕ}
    (hg : PR m g) (hh : PR (m + 2) h) (hb : PR m b) :
    PR m (fun v => Nat.rec (g v) (fun n acc => h (Fin.cons n (Fin.cons acc v))) (b v)) := by
  let hs : Fin (m + 1) → (Fin m → ℕ) → ℕ := Fin.cons b (fun i v => v i)
  have hhs : ∀ j : Fin (m + 1), PR m (hs j) := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa [hs] using hb
    · intro i; simpa [hs] using PR.proj m i
  refine (PR.comp (PR.prec hg hh) hhs).of_eq fun v => ?_
  have htail : (fun i : Fin m => hs i.succ v) = v := by
    funext i; simp [hs]
  simp only [hs, Fin.cons_zero, htail]

/-- Addition `x + y`. -/
lemma PR.add2 : PR 2 (fun v => v 0 + v 1) := by
  have hp := PR.prec (PR.proj 1 0) (PR.comp1 PR.succ (PR.proj 3 1))
  refine hp.of_eq fun v => ?_
  have h1 : ∀ n a, (Nat.rec a (fun _ acc => acc + 1) n : ℕ) = n + a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih => change (Nat.rec a (fun _ acc => acc + 1) n) + 1 = n + 1 + a; omega
  simpa [Fin.cons_succ, Fin.cons_zero] using h1 (v 0) (v 1)

lemma PR.add {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => f v + g v) :=
  PR.comp2 PR.add2 hf hg

/-- Predecessor `x - 1`. -/
lemma PR.pred1 : PR 1 (fun v => v 0 - 1) := by
  have hp := PR.prec (PR.zero 0) (PR.proj 2 0)
  refine hp.of_eq fun v => ?_
  cases v 0 <;> rfl

lemma PR.pred {m : ℕ} {f : (Fin m → ℕ) → ℕ} (hf : PR m f) :
    PR m (fun v => f v - 1) :=
  PR.comp1 (g := fun x => x - 1) PR.pred1 hf

/-- Truncated subtraction `x - y`. -/
lemma PR.sub2 : PR 2 (fun v => v 0 - v 1) := by
  have hp := PR.prec (PR.proj 1 0) (PR.comp1 (g := fun x => x - 1) PR.pred1 (PR.proj 3 1))
  have hswap : PR 2 (fun v => v 1 - v 0) := by
    refine hp.of_eq fun v => ?_
    have h1 : ∀ n a, (Nat.rec a (fun _ acc => acc - 1) n : ℕ) = a - n := by
      intro n a
      induction n with
      | zero => simp
      | succ n ih =>
        change (Nat.rec a (fun _ acc => acc - 1) n) - 1 = a - (n + 1)
        rw [ih]; omega
    simpa [Fin.cons_succ, Fin.cons_zero] using h1 (v 0) (v 1)
  exact PR.comp2 (g := fun a b => b - a) hswap (PR.proj 2 1) (PR.proj 2 0)

lemma PR.sub {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => f v - g v) :=
  PR.comp2 PR.sub2 hf hg

/-- Multiplication `x * y`. -/
lemma PR.mul2 : PR 2 (fun v => v 0 * v 1) := by
  have hp := PR.prec (PR.zero 1) (PR.add (PR.proj 3 1) (PR.proj 3 2))
  refine hp.of_eq fun v => ?_
  have h1 : ∀ n a, (Nat.rec 0 (fun _ acc => acc + a) n : ℕ) = n * a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec 0 (fun _ acc => acc + a) n) + a = (n + 1) * a
      rw [ih]; ring
  exact h1 (v 0) (v 1)

lemma PR.mul {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => f v * g v) :=
  PR.comp2 PR.mul2 hf hg

/-- Exponentiation `x ^ y`. -/
lemma PR.pow2 : PR 2 (fun v => v 0 ^ v 1) := by
  have hp := PR.prec (PR.const 1 1) (PR.mul (PR.proj 3 1) (PR.proj 3 2))
  have hswap : PR 2 (fun v => v 1 ^ v 0) := by
    refine hp.of_eq fun v => ?_
    have h1 : ∀ n a, (Nat.rec 1 (fun _ acc => acc * a) n : ℕ) = a ^ n := by
      intro n a
      induction n with
      | zero => simp
      | succ n ih =>
        change (Nat.rec 1 (fun _ acc => acc * a) n) * a = a ^ (n + 1)
        rw [ih, pow_succ]
    exact h1 (v 0) (v 1)
  exact PR.comp2 (g := fun a b => b ^ a) hswap (PR.proj 2 1) (PR.proj 2 0)

lemma PR.pow {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => f v ^ g v) :=
  PR.comp2 PR.pow2 hf hg

/-- Factorial `n!`. -/
lemma PR.factorial1 : PR 1 (fun v => Nat.factorial (v 0)) := by
  have hp := PR.prec (PR.const 0 1)
    (PR.mul (PR.add (PR.proj 2 0) (PR.const 2 1)) (PR.proj 2 1))
  refine hp.of_eq fun v => ?_
  have h1 : ∀ n, (Nat.rec 1 (fun k acc => (k + 1) * acc) n : ℕ) = Nat.factorial n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (n + 1) * (Nat.rec 1 (fun k acc => (k + 1) * acc) n) = Nat.factorial (n + 1)
      rw [ih]; rfl
  exact h1 (v 0)

lemma PR.factorial {m : ℕ} {f : (Fin m → ℕ) → ℕ} (hf : PR m f) :
    PR m (fun v => Nat.factorial (f v)) :=
  PR.comp1 (g := Nat.factorial) PR.factorial1 hf

/-- Indicator `if x = 0 then 1 else 0`. -/
lemma PR.isZero1 : PR 1 (fun v => if v 0 = 0 then 1 else 0) := by
  exact (PR.sub (PR.const 1 1) (PR.proj 1 0)).of_eq fun v => by
    cases v 0 <;> simp

lemma PR.isPos1 : PR 1 (fun v => if v 0 = 0 then 0 else 1) := by
  exact (PR.sub (PR.const 1 1) PR.isZero1).of_eq fun v => by
    cases v 0 <;> simp

lemma PR.ifZero {m : ℕ} {c a b : (Fin m → ℕ) → ℕ}
    (hc : PR m c) (ha : PR m a) (hb : PR m b) :
    PR m (fun v => if c v = 0 then a v else b v) := by
  have h1 : PR m (fun v => if c v = 0 then 1 else 0) :=
    PR.comp1 (g := fun x => if x = 0 then 1 else 0) PR.isZero1 hc
  have h2 : PR m (fun v => if c v = 0 then 0 else 1) :=
    PR.comp1 (g := fun x => if x = 0 then 0 else 1) PR.isPos1 hc
  refine (PR.add (PR.mul h1 ha) (PR.mul h2 hb)).of_eq fun v => ?_
  by_cases h0 : c v = 0 <;> simp [h0]

lemma PR.leInd {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => if f v ≤ g v then 1 else 0) := by
  refine (PR.comp1 (g := fun x => if x = 0 then 1 else 0) PR.isZero1 (PR.sub hf hg)).of_eq fun v => ?_
  by_cases h : f v ≤ g v
  · simp [h, Nat.sub_eq_zero_of_le h]
  · have hpos : f v - g v ≠ 0 := by omega
    simp [h, hpos]

lemma PR.ifLe {m : ℕ} {x y a b : (Fin m → ℕ) → ℕ}
    (hx : PR m x) (hy : PR m y) (ha : PR m a) (hb : PR m b) :
    PR m (fun v => if x v ≤ y v then a v else b v) := by
  refine (PR.ifZero (PR.sub hx hy) ha hb).of_eq fun v => ?_
  by_cases h : x v ≤ y v
  · simp [h, Nat.sub_eq_zero_of_le h]
  · have hpos : x v - y v ≠ 0 := by omega
    simp [h, hpos]

lemma PR.min {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => Min.min (f v) (g v)) := by
  refine (PR.ifLe hf hg hf hg).of_eq fun v => ?_
  by_cases h : f v ≤ g v
  · simp [h]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]

lemma PR.max {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => Max.max (f v) (g v)) := by
  refine (PR.ifLe hf hg hg hf).of_eq fun v => ?_
  by_cases h : f v ≤ g v
  · simp [h]
  · simp [h, Nat.max_eq_left (Nat.le_of_not_le h)]

/-- Bounded sum `∑ i ∈ Finset.range (b v), term i v`. -/
lemma PR.sumRange {m : ℕ} {b : (Fin m → ℕ) → ℕ} {term : ℕ → (Fin m → ℕ) → ℕ}
    (hb : PR m b)
    (hterm : PR (m + 1) (fun w => term (w 0) (fun i => w i.succ))) :
    PR m (fun v => ∑ i ∈ Finset.range (b v), term i v) := by
  have hstep : PR (m + 2) (fun w => w 1 + term (w 0) (fun i => w i.succ.succ)) := by
    have ht' : PR (m + 2) (fun w => term (w 0) (fun i => w i.succ.succ)) := by
      let hs : Fin (m + 1) → (Fin (m + 2) → ℕ) → ℕ :=
        Fin.cons (fun w => w 0) (fun i w => w i.succ.succ)
      have hhs : ∀ j, PR (m + 2) (hs j) := by
        intro j
        refine Fin.cases ?_ ?_ j
        · exact PR.proj (m + 2) 0
        · intro i; exact PR.proj (m + 2) i.succ.succ
      exact (PR.comp hterm hhs).of_eq fun w => by simp [hs]
    exact PR.add (PR.proj (m + 2) 1) ht'
  refine (PR.natRec (PR.zero m) hstep hb).of_eq fun v => ?_
  have hrec : ∀ n, (Nat.rec 0 (fun k acc => acc + term k v) n : ℕ) =
      ∑ i ∈ Finset.range n, term i v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec 0 (fun k acc => acc + term k v) n) + term n v =
        ∑ i ∈ Finset.range (n + 1), term i v
      rw [ih, Finset.sum_range_succ]
  simpa [Fin.cons_zero, Fin.cons_succ] using hrec (b v)

/-- Exact natural-number division `a / b`. -/
lemma PR.div2 : PR 2 (fun v => v 0 / v 1) := by
  have hterm : PR 3 (fun w => if (w 0 + 1) * w 2 ≤ w 1 then 1 else 0) :=
    PR.leInd (PR.mul (PR.add (PR.proj 3 0) (PR.const 3 1)) (PR.proj 3 2)) (PR.proj 3 1)
  have hsum : PR 2 (fun v => ∑ i ∈ Finset.range (v 0), if (i + 1) * v 1 ≤ v 0 then 1 else 0) :=
    PR.sumRange (PR.proj 2 0) (hterm.of_eq fun w => by simp [Fin.succ])
  refine (PR.ifZero (PR.proj 2 1) (PR.zero 2) hsum).of_eq fun v => ?_
  by_cases hb : v 1 = 0
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have hbpos : 0 < v 1 := Nat.pos_of_ne_zero hb
    have hfilt : (∑ i ∈ Finset.range (v 0), if (i + 1) * v 1 ≤ v 0 then 1 else 0) =
        ((Finset.range (v 0)).filter (fun i => (i + 1) * v 1 ≤ v 0)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hfilt]
    have hset : (Finset.range (v 0)).filter (fun i => (i + 1) * v 1 ≤ v 0) =
        Finset.range (v 0 / v 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨_, hle⟩
        have := (Nat.le_div_iff_mul_le hbpos).mpr hle
        omega
      · intro hlt
        refine ⟨lt_of_lt_of_le hlt (Nat.div_le_self _ _), ?_⟩
        exact (Nat.le_div_iff_mul_le hbpos).mp (by omega)
    rw [hset, Finset.card_range]

lemma PR.div {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => f v / g v) :=
  PR.comp2 PR.div2 hf hg

/-- Maximum of `f 0, f 1, ..., f n`. -/
def maxUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => Max.max (maxUpTo f n) (f (n + 1))

lemma le_maxUpTo (f : ℕ → ℕ) : ∀ {n i : ℕ}, i ≤ n → f i ≤ maxUpTo f n
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; exact le_rfl
  | n + 1, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (le_maxUpTo f (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

lemma exists_maxUpTo_eq (f : ℕ → ℕ) : ∀ n : ℕ, ∃ i ≤ n, maxUpTo f n = f i
  | 0 => ⟨0, le_rfl, rfl⟩
  | n + 1 => by
    obtain ⟨i, hi, heq⟩ := exists_maxUpTo_eq f n
    by_cases hle : maxUpTo f n ≤ f (n + 1)
    · exact ⟨n + 1, le_rfl, by rw [maxUpTo, Nat.max_eq_right hle]⟩
    · exact ⟨i, by omega, by rw [maxUpTo, Nat.max_eq_left (Nat.le_of_not_le hle), heq]⟩

lemma PR.maxRange {m : ℕ} {b : (Fin m → ℕ) → ℕ} {term : ℕ → (Fin m → ℕ) → ℕ}
    (hb : PR m b)
    (hterm : PR (m + 1) (fun w => term (w 0) (fun i => w i.succ))) :
    PR m (fun v => maxUpTo (fun i => term i v) (b v)) := by
  have hbase : PR m (fun v => term 0 v) := by
    let hs : Fin (m + 1) → (Fin m → ℕ) → ℕ := Fin.cons (fun _ => 0) (fun i v => v i)
    have hhs : ∀ j, PR m (hs j) := by
      intro j
      refine Fin.cases ?_ ?_ j
      · exact PR.zero m
      · intro i; exact PR.proj m i
    exact (PR.comp hterm hhs).of_eq fun v => by simp [hs]
  have hstep : PR (m + 2) (fun w => Max.max (w 1) (term (w 0 + 1) (fun i => w i.succ.succ))) := by
    have ht' : PR (m + 2) (fun w => term (w 0 + 1) (fun i => w i.succ.succ)) := by
      let hs : Fin (m + 1) → (Fin (m + 2) → ℕ) → ℕ :=
        Fin.cons (fun w => w 0 + 1) (fun i w => w i.succ.succ)
      have hhs : ∀ j, PR (m + 2) (hs j) := by
        intro j
        refine Fin.cases ?_ ?_ j
        · exact PR.add (PR.proj (m + 2) 0) (PR.const (m + 2) 1)
        · intro i; exact PR.proj (m + 2) i.succ.succ
      exact (PR.comp hterm hhs).of_eq fun w => by simp [hs]
    exact PR.max (PR.proj (m + 2) 1) ht'
  refine (PR.natRec hbase hstep hb).of_eq fun v => ?_
  have hrec : ∀ n, (Nat.rec (term 0 v) (fun k acc => Max.max acc (term (k + 1) v)) n : ℕ) =
      maxUpTo (fun i => term i v) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change Max.max (Nat.rec (term 0 v) (fun k acc => Max.max acc (term (k + 1) v)) n) (term (n + 1) v) =
        maxUpTo (fun i => term i v) (n + 1)
      rw [ih]; rfl
  simpa [Fin.cons_zero, Fin.cons_succ] using hrec (b v)

/-- Floor of `log₂(A / B)` for `0 < B ≤ A`, defined directly as a bounded sum. -/
def floorLog2Div (A B : ℕ) : ℕ :=
  ∑ i ∈ Finset.range A, if B * 2 ^ (i + 1) ≤ A then 1 else 0

lemma floorLog2Div_spec {A B : ℕ} (hB : 0 < B) (hBA : B ≤ A) :
    B * 2 ^ floorLog2Div A B ≤ A ∧ A < B * 2 ^ (floorLog2Div A B + 1) := by
  classical
  let P : ℕ → Prop := fun i => B * 2 ^ (i + 1) ≤ A
  have hnotA : ¬ P A := by
    dsimp [P]
    have hlt : A < 2 ^ (A + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self A))
    have hle : 2 ^ (A + 1) ≤ B * 2 ^ (A + 1) := Nat.le_mul_of_pos_left _ hB
    omega
  have hex : ∃ j, ¬ P j := ⟨A, hnotA⟩
  let k := Nat.find hex
  have hk_not : ¬ P k := Nat.find_spec hex
  have hlt_A : ∀ i, P i → i < A := by
    intro i hi
    have h1 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (i + 1) ≤ B * 2 ^ (i + 1) := Nat.le_mul_of_pos_left _ hB
    omega
  have hanti : ∀ {i j}, i ≤ j → P j → P i := by
    intro i j hij hj
    dsimp [P] at hj ⊢
    exact le_trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hij))) hj
  have hfilt : (Finset.range A).filter (fun i => B * 2 ^ (i + 1) ≤ A) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hi⟩
      by_contra hge
      exact hk_not (hanti (Nat.le_of_not_lt hge) hi)
    · intro hik
      have hi : P i := by
        by_contra hni
        exact Nat.not_lt.mpr (Nat.find_min' hex hni) hik
      exact ⟨hlt_A i hi, hi⟩
  have hval : floorLog2Div A B = k := by
    unfold floorLog2Div
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_range]
  rw [hval]
  refine ⟨?_, ?_⟩
  · cases hk : k with
    | zero => simpa using hBA
    | succ m =>
      have hm : P m := by
        by_contra hnm
        have := Nat.find_min' hex hnm
        omega
      exact hm
  · exact Nat.lt_of_not_le hk_not

lemma PR.floorLog2Div2 : PR 2 (fun v => floorLog2Div (v 0) (v 1)) := by
  have hterm : PR 3 (fun w => if w 2 * 2 ^ (w 0 + 1) ≤ w 1 then 1 else 0) :=
    PR.leInd
      (PR.mul (PR.proj 3 2) (PR.pow (PR.const 3 2) (PR.add (PR.proj 3 0) (PR.const 3 1))))
      (PR.proj 3 1)
  exact PR.sumRange (PR.proj 2 0) (hterm.of_eq fun w => by simp [Fin.succ])

lemma PR.floorLog2Div {m : ℕ} {f g : (Fin m → ℕ) → ℕ} (hf : PR m f) (hg : PR m g) :
    PR m (fun v => floorLog2Div (f v) (g v)) :=
  PR.comp2 PR.floorLog2Div2 hf hg

/-- Fixed-point power `fpPow x D s ≈ D * (x / D)^s`. -/
def fpPow (x D : ℕ) : ℕ → ℕ
  | 0 => D
  | n + 1 => (fpPow x D n * x) / D

lemma PR.fpPow3 : PR 3 (fun v => fpPow (v 0) (v 1) (v 2)) := by
  have hstep : PR 5 (fun w => (w 1 * w 2) / w 3) :=
    PR.div (PR.mul (PR.proj 5 1) (PR.proj 5 2)) (PR.proj 5 3)
  refine (PR.natRec (PR.proj 3 1) hstep (PR.proj 3 2)).of_eq fun v => ?_
  have hrec : ∀ s, (Nat.rec (v 1) (fun _ acc => (acc * v 0) / v 1) s : ℕ) = fpPow (v 0) (v 1) s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      change ((Nat.rec (v 1) (fun _ acc => (acc * v 0) / v 1) s) * v 0) / v 1 =
        fpPow (v 0) (v 1) (s + 1)
      rw [ih]; rfl
  exact hrec (v 2)

lemma PR.fpPow {m : ℕ} {x D s : (Fin m → ℕ) → ℕ}
    (hx : PR m x) (hD : PR m D) (hs : PR m s) :
    PR m (fun v => fpPow (x v) (D v) (s v)) :=
  PR.comp3 PR.fpPow3 hx hD hs

end InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport
