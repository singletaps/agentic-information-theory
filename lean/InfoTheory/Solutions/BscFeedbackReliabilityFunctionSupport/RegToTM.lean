import InfoTheory.Problems.BscFeedbackReliabilityFunction

/-!
# Register-Machine to Single-Tape Binary Turing-Machine Compiler

This module compiles any `K`-register counter machine (`RegProg K`, with `7 ≤ K`)
into the frozen single-tape binary `TuringMachine` of
`InfoTheory.Problems.BscFeedbackReliabilityFunction`.

Tape layout on `ℤ → Bool`:
- Cells `p ≥ 0` start with the unary query `encodeQuery pNum pDen rNum rDen tNum tDen prec`.
- Cell `-1` starts `false` and serves as the boundary between the positive input tape
  and the negative logical tape.
- Negative cells `p ≤ -2` encode a 4-symbol logical tape `ℕ → Sym` (`blank`, `one`, `sep`, `wall`)
  using two physical bits per logical cell `j : ℕ`:
  `phys0 j = -2*j - 2` and `phys1 j = -2*j - 3`.
- A register vector `regs : Fin K → ℕ` is encoded as
  `wall :: (1^{regs 0} sep) ++ ... ++ (1^{regs (K-1)} sep)` followed by `blank`s.
-/

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport

open InfoTheory.Problems.BscFeedbackReliabilityFunction

/-! ### 1. Register Machine Definition and Operational Semantics -/

inductive RegInstr (K L : ℕ) where
  | inc (r : Fin K) (next : Fin L)
  | decj (r : Fin K) (ifZero ifPos : Fin L)
  | halt (out : Bool)

structure RegProg (K : ℕ) where
  numInstr : ℕ
  hpos : 0 < numInstr
  code : Fin numInstr → RegInstr K numInstr

/-- Big-step halting semantics for a `K`-register machine. -/
inductive RegHalts {K : ℕ} (P : RegProg K) : Fin P.numInstr → (Fin K → ℕ) → Bool → Prop where
  | halt {pc regs out} :
      P.code pc = .halt out →
      RegHalts P pc regs out
  | inc {pc r next regs out} :
      P.code pc = .inc r next →
      RegHalts P next (Function.update regs r (regs r + 1)) out →
      RegHalts P pc regs out
  | decZero {pc r z p regs out} :
      P.code pc = .decj r z p →
      regs r = 0 →
      RegHalts P z regs out →
      RegHalts P pc regs out
  | decPos {pc r z p v regs out} :
      P.code pc = .decj r z p →
      regs r = v + 1 →
      RegHalts P p (Function.update regs r v) out →
      RegHalts P pc regs out

/-- Initial register state loaded from the 7 unary query inputs. -/
def initQueryRegs (K : ℕ) (pNum pDen rNum rDen tNum tDen prec : ℕ) : Fin K → ℕ :=
  fun i =>
    match i.1 with
    | 0 => pNum
    | 1 => pDen
    | 2 => rNum
    | 3 => rDen
    | 4 => tNum
    | 5 => tDen
    | 6 => prec
    | _ => 0

/-! ### 2. Abstract Named-State Binary Turing Machine and Compilation to `TuringMachine` -/

structure BinTM (S : Type*) where
  start : S
  halt : S
  h_ne : start ≠ halt
  trans : S → Bool → S × Bool × Bool

abbrev BinCfg (S : Type*) := S × ℤ × (ℤ → Bool)

def binStep {S : Type*} [DecidableEq S] (M : BinTM S) (cfg : BinCfg S) : BinCfg S :=
  if cfg.1 = M.halt then cfg
  else
    let res := M.trans cfg.1 (cfg.2.2 cfg.2.1)
    let newTape : ℤ → Bool := fun p => if p = cfg.2.1 then res.2.1 else cfg.2.2 p
    let newHead : ℤ := if res.2.2 then cfg.2.1 + 1 else cfg.2.1 - 1
    (res.1, newHead, newTape)

def binRun {S : Type*} [DecidableEq S] (M : BinTM S) (steps : ℕ) (cfg : BinCfg S) : BinCfg S :=
  Nat.rec cfg (fun _ c => binStep M c) steps

def BinReaches {S : Type*} [DecidableEq S] (M : BinTM S) (c₁ c₂ : BinCfg S) : Prop :=
  ∃ steps : ℕ, binRun M steps c₁ = c₂

lemma binRun_zero {S : Type*} [DecidableEq S] (M : BinTM S) (c : BinCfg S) :
    binRun M 0 c = c := rfl

lemma binRun_succ {S : Type*} [DecidableEq S] (M : BinTM S) (n : ℕ) (c : BinCfg S) :
    binRun M (n + 1) c = binStep M (binRun M n c) := rfl

lemma binRun_add {S : Type*} [DecidableEq S] (M : BinTM S) (a b : ℕ) (c : BinCfg S) :
    binRun M (a + b) c = binRun M b (binRun M a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, binRun_succ, binRun_succ, ih]

lemma BinReaches.refl {S : Type*} [DecidableEq S] (M : BinTM S) (c : BinCfg S) :
    BinReaches M c c := ⟨0, rfl⟩

lemma BinReaches.trans {S : Type*} [DecidableEq S] {M : BinTM S} {c₁ c₂ c₃ : BinCfg S}
    (h₁ : BinReaches M c₁ c₂) (h₂ : BinReaches M c₂ c₃) : BinReaches M c₁ c₃ := by
  rcases h₁ with ⟨n₁, rfl⟩
  rcases h₂ with ⟨n₂, rfl⟩
  exact ⟨n₁ + n₂, binRun_add M n₁ n₂ c₁⟩

lemma BinReaches.step {S : Type*} [DecidableEq S] {M : BinTM S} {c₁ c₂ : BinCfg S}
    (h : binStep M c₁ = c₂) : BinReaches M c₁ c₂ :=
  ⟨1, h⟩

lemma BinReaches.step_trans {S : Type*} [DecidableEq S] {M : BinTM S} {c₁ c₂ c₃ : BinCfg S}
    (h₁ : binStep M c₁ = c₂) (h₂ : BinReaches M c₂ c₃) : BinReaches M c₁ c₃ :=
  (BinReaches.step h₁).trans h₂

/-- Standard initial tape from a bit list `inp`. -/
def initTape (inp : List Bool) : ℤ → Bool :=
  fun p => if 0 ≤ p then inp.getD p.toNat false else false

/-- Every finite named-state binary TM compiles to Mergen's `TuringMachine` preserving `tmOutputs`. -/
theorem BinTM.exists_turingMachine {S : Type*} [Fintype S] [DecidableEq S] (M : BinTM S) :
    ∃ T : TuringMachine,
      ∀ (inp : List Bool) (out : Bool),
        (∃ tape : ℤ → Bool, ∃ h : ℤ,
          BinReaches M (M.start, 0, initTape inp) (M.halt, h, tape) ∧ tape 0 = out) →
        tmOutputs T inp out := by
  have hcard : 1 < Fintype.card S := by
    have h2 : 2 ≤ Fintype.card S := by
      have hsub : ({M.start, M.halt} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
      have hc : ({M.start, M.halt} : Finset S).card = 2 := Finset.card_pair M.h_ne
      calc 2 = ({M.start, M.halt} : Finset S).card := hc.symm
        _ ≤ (Finset.univ : Finset S).card := Finset.card_le_card hsub
        _ = Fintype.card S := rfl
    omega
  let N := Fintype.card S
  let f0 : Fin N := ⟨0, by omega⟩
  let f1 : Fin N := ⟨1, hcard⟩
  have hf01 : f0 ≠ f1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let e0 : S ≃ Fin N := Fintype.equivFin S
  let e1 : S ≃ Fin N := e0.trans (Equiv.swap (e0 M.halt) f0)
  have he1_halt : e1 M.halt = f0 := by
    simp [e1]
  have he1_start_ne : e1 M.start ≠ f0 := by
    intro h
    have : M.start = M.halt := e1.injective (h.trans he1_halt.symm)
    exact M.h_ne this
  let e : S ≃ Fin N := e1.trans (Equiv.swap (e1 M.start) f1)
  have he_halt : e M.halt = f0 := by
    simp only [e, Equiv.trans_apply, he1_halt]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm he1_start_ne) hf01
  have he_start : e M.start = f1 := by
    simp [e]
  let T : TuringMachine :=
    { numStates := N
      hpos := hcard
      trans := fun q b =>
        let r := M.trans (e.symm q) b
        (e r.1, r.2.1, r.2.2) }
  have hsim : ∀ (steps : ℕ) (cfg : BinCfg S),
      tmRun T steps ⟨e cfg.1, cfg.2.1, cfg.2.2⟩ =
        ⟨e (binRun M steps cfg).1, (binRun M steps cfg).2.1, (binRun M steps cfg).2.2⟩ := by
    intro steps cfg
    induction steps with
    | zero => rfl
    | succ n ih =>
      change tmStep T (tmRun T n ⟨e cfg.1, cfg.2.1, cfg.2.2⟩) = _
      rw [ih]
      set c := binRun M n cfg
      change tmStep T ⟨e c.1, c.2.1, c.2.2⟩ = ⟨e (binStep M c).1, (binStep M c).2.1, (binStep M c).2.2⟩
      unfold tmStep binStep
      have hiff : (e c.1).1 = 0 ↔ c.1 = M.halt := by
        constructor
        · intro h0
          have hfeq : e c.1 = f0 := Fin.ext h0
          exact e.injective (hfeq.trans he_halt.symm)
        · intro hh
          rw [hh, he_halt]
      by_cases hh : c.1 = M.halt
      · have h0 : (e c.1).1 = 0 := hiff.mpr hh
        rw [hh] at h0
        simp only [hh, h0, ↓reduceIte]
      · have h0 : (e c.1).1 ≠ 0 := mt hiff.mp hh
        simp only [hh, h0, ↓reduceIte, T, Equiv.symm_apply_apply]
  refine ⟨T, fun inp out ⟨tape, h, ⟨steps, hrun⟩, h0⟩ => ?_⟩
  unfold tmOutputs
  refine ⟨steps, ?_⟩
  have hinit : (⟨⟨1, T.hpos⟩, 0, fun p => if 0 ≤ p then inp.getD p.toNat false else false⟩ : TMConfig T) =
      ⟨e M.start, 0, initTape inp⟩ := by
    rw [he_start]; rfl
  rw [hinit, hsim steps (M.start, 0, initTape inp), hrun]
  simp [he_halt, f0, h0]

/-! ### 3. Four-Symbol 2-Bit Logical Tape on Negative Cells `≤ -2` -/

inductive Sym where
  | blank
  | one
  | sep
  | wall
  deriving DecidableEq

instance : Fintype Sym where
  elems := {.blank, .one, .sep, .wall}
  complete := fun s => by cases s <;> simp

def symBit0 : Sym → Bool
  | .blank => false
  | .one   => true
  | .sep   => false
  | .wall  => true

def symBit1 : Sym → Bool
  | .blank => false
  | .one   => false
  | .sep   => true
  | .wall  => true

def symOfBits (b0 b1 : Bool) : Sym :=
  match b0, b1 with
  | false, false => .blank
  | true,  false => .one
  | false, true  => .sep
  | true,  true  => .wall

@[simp] lemma symOfBits_symBit (s : Sym) : symOfBits (symBit0 s) (symBit1 s) = s := by
  cases s <;> rfl

def phys0 (j : ℕ) : ℤ := -2 * (j : ℤ) - 2
def phys1 (j : ℕ) : ℤ := -2 * (j : ℤ) - 3

lemma phys0_le (j : ℕ) : phys0 j ≤ -2 := by unfold phys0; omega
lemma phys1_le (j : ℕ) : phys1 j ≤ -3 := by unfold phys1; omega
lemma phys0_ne_phys1 (j k : ℕ) : phys0 j ≠ phys1 k := by unfold phys0 phys1; omega
lemma phys0_inj {j k : ℕ} (h : phys0 j = phys0 k) : j = k := by unfold phys0 at h; omega
lemma phys1_inj {j k : ℕ} (h : phys1 j = phys1 k) : j = k := by unfold phys1 at h; omega

def TapeMatches (tape : ℤ → Bool) (cells : ℕ → Sym) : Prop :=
  ∀ j : ℕ, tape (phys0 j) = symBit0 (cells j) ∧ tape (phys1 j) = symBit1 (cells j)

def tapeWriteSym (tape : ℤ → Bool) (j : ℕ) (s : Sym) : ℤ → Bool :=
  fun p =>
    if p = phys0 j then symBit0 s
    else if p = phys1 j then symBit1 s
    else tape p

lemma tapeMatches_writeSym {tape : ℤ → Bool} {cells : ℕ → Sym}
    (hm : TapeMatches tape cells) (j : ℕ) (s : Sym) :
    TapeMatches (tapeWriteSym tape j s) (Function.update cells j s) := by
  intro k
  by_cases hkj : k = j
  · subst hkj
    have hne : phys1 k ≠ phys0 k := (phys0_ne_phys1 k k).symm
    simp [tapeWriteSym, hne]
  · have h0 : phys0 k ≠ phys0 j := fun h => hkj (phys0_inj h)
    have h1 : phys0 k ≠ phys1 j := phys0_ne_phys1 k j
    have h2 : phys1 k ≠ phys0 j := (phys0_ne_phys1 j k).symm
    have h3 : phys1 k ≠ phys1 j := fun h => hkj (phys1_inj h)
    simp [tapeWriteSym, h0, h1, h2, h3, hkj, (hm k).1, (hm k).2]

lemma tapeWriteSym_ge_neg1 (tape : ℤ → Bool) (j : ℕ) (s : Sym) {p : ℤ} (hp : -1 ≤ p) :
    tapeWriteSym tape j s p = tape p := by
  have h0 : p ≠ phys0 j := by unfold phys0; omega
  have h1 : p ≠ phys1 j := by unfold phys1; omega
  simp [tapeWriteSym, h0, h1]

/-! ### 4. List Encoding of `K` Registers on Logical Tape -/

def regSeg (v : ℕ) : List Sym :=
  List.replicate v Sym.one ++ [Sym.sep]

def encodeRegsList {K : ℕ} (regs : Fin K → ℕ) : List Sym :=
  Sym.wall :: (List.finRange K).flatMap (fun r => regSeg (regs r))

def listToCells (L : List Sym) : ℕ → Sym :=
  fun j => L.getD j Sym.blank

lemma listToCells_lt {L : List Sym} {j : ℕ} (hj : j < L.length) :
    listToCells L j = L[j] := by
  unfold listToCells
  simp [List.getD_eq_getElem?_getD, hj]

lemma listToCells_ge {L : List Sym} {j : ℕ} (hj : L.length ≤ j) :
    listToCells L j = Sym.blank := by
  unfold listToCells
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
  rfl

lemma listToCells_update_eq {L : List Sym} {j : ℕ} (hj : j < L.length) (s : Sym) :
    Function.update (listToCells L) j s = listToCells (L.set j s) := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    have hlt : k < (L.set k s).length := by simpa using hj
    rw [Function.update_self, listToCells_lt hlt, List.getElem_set_self]
  · rw [Function.update_of_ne hkj]
    unfold listToCells
    by_cases hk : k < L.length
    · have hk' : k < (L.set j s).length := by simpa using hk
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
          List.getElem_set_ne (Ne.symm hkj)]
    · have hge : L.length ≤ k := Nat.le_of_not_lt hk
      have hge' : (L.set j s).length ≤ k := by simpa using hge
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hge, List.getElem?_eq_none hge']

lemma listToCells_update_append {L : List Sym} (s : Sym) :
    Function.update (listToCells L) L.length s = listToCells (L ++ [s]) := by
  funext k
  by_cases hk : k = L.length
  · subst hk
    have hlt : L.length < (L ++ [s]).length := by simp
    rw [Function.update_self, listToCells_lt hlt]
    simp
  · rw [Function.update_of_ne hk]
    by_cases hlt : k < L.length
    · have hlt' : k < (L ++ [s]).length := by simp; omega
      rw [listToCells_lt hlt, listToCells_lt hlt', List.getElem_append_left hlt]
    · have hge : L.length ≤ k := Nat.le_of_not_lt hlt
      have hge' : (L ++ [s]).length ≤ k := by simp; omega
      rw [listToCells_ge hge, listToCells_ge hge']

lemma listToCells_update_dropLast {L : List Sym} {s : Sym} :
    Function.update (listToCells (L ++ [s])) L.length Sym.blank = listToCells L := by
  funext k
  by_cases hk : k = L.length
  · subst hk
    rw [Function.update_self, listToCells_ge le_rfl]
  · rw [Function.update_of_ne hk]
    by_cases hlt : k < L.length
    · have hlt' : k < (L ++ [s]).length := by simp; omega
      rw [listToCells_lt hlt, listToCells_lt hlt', List.getElem_append_left hlt]
    · have hge : L.length ≤ k := Nat.le_of_not_lt hlt
      have hge' : (L ++ [s]).length ≤ k := by simp; omega
      rw [listToCells_ge hge, listToCells_ge hge']

lemma regSeg_no_blank_wall (v : ℕ) :
    ∀ s ∈ regSeg v, s ≠ Sym.blank ∧ s ≠ Sym.wall := by
  intro s hs
  simp only [regSeg, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
  rcases hs with ⟨_, rfl⟩ | rfl <;> decide

lemma regSeg_count_sep (v : ℕ) : (regSeg v).count Sym.sep = 1 := by
  induction v with
  | zero => simp [regSeg]
  | succ v ih =>
    simpa [regSeg, List.replicate_succ] using ih

lemma finRange_split {K : ℕ} (r : Fin K) :
    List.finRange K = (List.finRange K).take r.1 ++ [r] ++ (List.finRange K).drop (r.1 + 1) := by
  have hr : r.1 < (List.finRange K).length := by simp
  have hget : (List.finRange K)[r.1] = r := by simp
  have h1 := (List.take_append_drop r.1 (List.finRange K)).symm
  have h2 := (List.cons_getElem_drop_succ (h := hr)).symm
  rw [hget] at h2
  calc List.finRange K
      = (List.finRange K).take r.1 ++ (List.finRange K).drop r.1 := h1
    _ = (List.finRange K).take r.1 ++ (r :: (List.finRange K).drop (r.1 + 1)) := by rw [h2]
    _ = (List.finRange K).take r.1 ++ [r] ++ (List.finRange K).drop (r.1 + 1) := by simp [List.append_assoc]

def prefixSyms {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) : List Sym :=
  ((List.finRange K).take r.1).flatMap (fun i => regSeg (regs i))

def suffixSyms {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) : List Sym :=
  ((List.finRange K).drop (r.1 + 1)).flatMap (fun i => regSeg (regs i))

lemma encodeRegsList_split {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) :
    encodeRegsList regs = Sym.wall :: (prefixSyms regs r ++ regSeg (regs r) ++ suffixSyms regs r) := by
  unfold encodeRegsList prefixSyms suffixSyms
  conv_lhs => rw [finRange_split r]
  simp [List.flatMap_append, List.append_assoc]

lemma prefixSyms_update {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v : ℕ) :
    prefixSyms (Function.update regs r v) r = prefixSyms regs r := by
  unfold prefixSyms
  refine List.flatMap_congr fun i hi => ?_
  have hlt : i.1 < r.1 := by
    have hmem := List.mem_iff_getElem.mp hi
    rcases hmem with ⟨idx, hidx, hval⟩
    rw [List.length_take, List.length_finRange, min_eq_left (Nat.le_of_lt r.2)] at hidx
    rw [List.getElem_take] at hval
    simp only [List.getElem_finRange] at hval
    rw [← hval]
    exact hidx
  have hne : i ≠ r := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
  simp [Function.update_of_ne hne]

lemma suffixSyms_update {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v : ℕ) :
    suffixSyms (Function.update regs r v) r = suffixSyms regs r := by
  unfold suffixSyms
  refine List.flatMap_congr fun i hi => ?_
  have hgt : r.1 < i.1 := by
    have hmem := List.mem_iff_getElem.mp hi
    rcases hmem with ⟨idx, hidx, hval⟩
    rw [List.getElem_drop] at hval
    simp only [List.getElem_finRange] at hval
    have hfin : (⟨r.1 + 1 + idx, by
        rw [List.length_drop, List.length_finRange] at hidx; omega⟩ : Fin K) = i := hval
    have hveq : r.1 + 1 + idx = i.1 := congrArg Fin.val hfin
    omega
  have hne : i ≠ r := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
  simp [Function.update_of_ne hne]

lemma encodeRegsList_update {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) (v : ℕ) :
    encodeRegsList (Function.update regs r v) =
      Sym.wall :: (prefixSyms regs r ++ regSeg v ++ suffixSyms regs r) := by
  rw [encodeRegsList_split, prefixSyms_update, suffixSyms_update, Function.update_self]

lemma prefixSyms_count_sep {K : ℕ} (regs : Fin K → ℕ) (r : Fin K) :
    (prefixSyms regs r).count Sym.sep = r.1 := by
  unfold prefixSyms
  have hflat : ∀ (L : List (Fin K)),
      (L.flatMap (fun i => regSeg (regs i))).count Sym.sep = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, List.count_append, regSeg_count_sep, ih, Nat.add_comm]
  rw [hflat, List.length_take, List.length_finRange, min_eq_left (Nat.le_of_lt r.2)]

lemma flatMap_regSeg_no_blank_wall {K : ℕ} (regs : Fin K → ℕ) (L : List (Fin K)) :
    ∀ s ∈ L.flatMap (fun i => regSeg (regs i)), s ≠ Sym.blank ∧ s ≠ Sym.wall := by
  intro s hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨i, _, hsi⟩
  exact regSeg_no_blank_wall (regs i) s hsi

lemma encodeRegsList_zero (K : ℕ) :
    encodeRegsList (fun _ : Fin K => 0) = Sym.wall :: List.replicate K Sym.sep := by
  unfold encodeRegsList
  congr 1
  have h : ∀ (L : List (Fin K)),
      L.flatMap (fun _ => regSeg 0) = List.replicate L.length Sym.sep := by
    intro L
    induction L with
    | nil => rfl
    | cons _ xs ih =>
      rw [List.flatMap_cons, List.length_cons, List.replicate_succ, ih]
      rfl
  rw [h, List.length_finRange]

/-! ### 5. Unified Binary Turing Machine Simulating Input Loading + `RegProg K` -/

inductive SymDir where
  | left   -- logical j ↦ j + 1 (physical head - 2)
  | right  -- logical j ↦ j - 1 (physical head + 2)
  | stay   -- logical j ↦ j     (physical head unchanged)
  deriving DecidableEq

instance : Fintype SymDir where
  elems := {.left, .right, .stay}
  complete := fun d => by cases d <;> simp

inductive IncRet (L : ℕ) where
  | fromLoad (i : Fin 7)
  | fromProg (next : Fin L)
  deriving DecidableEq

instance (L : ℕ) : Fintype (IncRet L) :=
  Fintype.ofEquiv (Fin 7 ⊕ Fin L)
    { toFun := Sum.elim IncRet.fromLoad IncRet.fromProg
      invFun := fun r => match r with | .fromLoad i => .inl i | .fromProg n => .inr n
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun r => by cases r <;> rfl }

/-- Logical 4-symbol machine states operating on negative cells `j : ℕ`. -/
inductive SymState (K L : ℕ) where
  | initWall
  | initSep (rem : Fin (K + 1))
  | initHome
  | incStart (ret : IncRet L) (r : Fin K)
  | incSeek (ret : IncRet L) (rem : Fin K)
  | incShift (ret : IncRet L) (carry : Sym)
  | decSeek (z p : Fin L) (rem : Fin K)
  | decScanEnd (p : Fin L)
  | decShift (p : Fin L) (carry : Sym)
  | retHome (ret : IncRet L)
  | exec (pc : Fin L)
  deriving DecidableEq

/-- Non-recursive target after a 4-step logical 2-bit operation completes. -/
inductive SymTarget (K L : ℕ) where
  | sym (q : SymState K L)
  | initDone
  | loadIncDone (i : Fin 7)
  | progHalt (out : Bool)
  deriving DecidableEq

/-- Clean non-recursive physical state type with trivial `Fintype`. -/
inductive MState (K L : ℕ) where
  | start
  | startToNeg
  | initToZero1
  | initToZero2
  | loadRead (i : Fin 7)
  | loadWalkLeft (i : Fin 7)
  | loadBack1 (i : Fin 7)
  | loadBack2 (i : Fin 7)
  | loadScanRight (i : Fin 7)
  | loadDoneWalkLeft
  | symRead0 (q : SymState K L)
  | symRead1 (q : SymState K L) (b0 : Bool)
  | symWrite0 (t : SymTarget K L) (b0' : Bool) (d : SymDir)
  | symStepL (t : SymTarget K L)
  | symStepR (t : SymTarget K L)
  | haltMove1 (out : Bool)
  | haltMove2 (out : Bool)
  | haltWrite (out : Bool)
  | halt
  deriving DecidableEq

instance (K L : ℕ) : Fintype (SymState K L) :=
  Fintype.ofEquiv
    (Unit ⊕ Fin (K + 1) ⊕ Unit ⊕
      (IncRet L × Fin K) ⊕ (IncRet L × Fin K) ⊕ (IncRet L × Sym) ⊕
      (Fin L × Fin L × Fin K) ⊕ Fin L ⊕ (Fin L × Sym) ⊕ IncRet L ⊕ Fin L)
    { toFun := fun x => match x with
        | .inl () => .initWall
        | .inr (.inl rem) => .initSep rem
        | .inr (.inr (.inl ())) => .initHome
        | .inr (.inr (.inr (.inl (ret, r)))) => .incStart ret r
        | .inr (.inr (.inr (.inr (.inl (ret, rem))))) => .incSeek ret rem
        | .inr (.inr (.inr (.inr (.inr (.inl (ret, c)))))) => .incShift ret c
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl (z, p, rem))))))) => .decSeek z p rem
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) => .decScanEnd p
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p, c))))))))) => .decShift p c
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ret))))))))) => .retHome ret
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr pc))))))))) => .exec pc
      invFun := fun q => match q with
        | .initWall => .inl ()
        | .initSep rem => .inr (.inl rem)
        | .initHome => .inr (.inr (.inl ()))
        | .incStart ret r => .inr (.inr (.inr (.inl (ret, r))))
        | .incSeek ret rem => .inr (.inr (.inr (.inr (.inl (ret, rem)))))
        | .incShift ret c => .inr (.inr (.inr (.inr (.inr (.inl (ret, c))))))
        | .decSeek z p rem => .inr (.inr (.inr (.inr (.inr (.inr (.inl (z, p, rem)))))))
        | .decScanEnd p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
        | .decShift p c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p, c)))))))))
        | .retHome ret => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ret)))))))))
        | .exec pc => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr pc)))))))))
      left_inv := fun x => by
        rcases x with ⟨⟩ | rem | ⟨⟩ | ⟨ret, r⟩ | ⟨ret, rem⟩ | ⟨ret, c⟩ |
          ⟨z, p, rem⟩ | p | ⟨p, c⟩ | ret | pc <;> rfl
      right_inv := fun q => by cases q <;> rfl }

instance (K L : ℕ) : Fintype (SymTarget K L) :=
  Fintype.ofEquiv (SymState K L ⊕ Unit ⊕ Fin 7 ⊕ Bool)
    { toFun := fun x => match x with
        | .inl q => .sym q
        | .inr (.inl ()) => .initDone
        | .inr (.inr (.inl i)) => .loadIncDone i
        | .inr (.inr (.inr b)) => .progHalt b
      invFun := fun t => match t with
        | .sym q => .inl q
        | .initDone => .inr (.inl ())
        | .loadIncDone i => .inr (.inr (.inl i))
        | .progHalt b => .inr (.inr (.inr b))
      left_inv := fun x => by rcases x with q | ⟨⟩ | i | b <;> rfl
      right_inv := fun t => by cases t <;> rfl }

instance (K L : ℕ) : Fintype (MState K L) :=
  Fintype.ofEquiv
    ((Fin 6) ⊕ (Fin 5 × Fin 7) ⊕ (SymState K L × Option Bool) ⊕
      (SymTarget K L × Bool × SymDir) ⊕ (SymTarget K L × Bool) ⊕ (Fin 3 × Bool))
    { toFun := fun x => match x with
        | .inl ⟨0, _⟩ => .start
        | .inl ⟨1, _⟩ => .startToNeg
        | .inl ⟨2, _⟩ => .initToZero1
        | .inl ⟨3, _⟩ => .initToZero2
        | .inl ⟨4, _⟩ => .loadDoneWalkLeft
        | .inl ⟨5, _⟩ => .halt
        | .inr (.inl (⟨0, _⟩, i)) => .loadRead i
        | .inr (.inl (⟨1, _⟩, i)) => .loadWalkLeft i
        | .inr (.inl (⟨2, _⟩, i)) => .loadBack1 i
        | .inr (.inl (⟨3, _⟩, i)) => .loadBack2 i
        | .inr (.inl (⟨4, _⟩, i)) => .loadScanRight i
        | .inr (.inr (.inl (q, none))) => .symRead0 q
        | .inr (.inr (.inl (q, some b))) => .symRead1 q b
        | .inr (.inr (.inr (.inl (t, b, d)))) => .symWrite0 t b d
        | .inr (.inr (.inr (.inr (.inl (t, false))))) => .symStepL t
        | .inr (.inr (.inr (.inr (.inl (t, true))))) => .symStepR t
        | .inr (.inr (.inr (.inr (.inr (⟨0, _⟩, b))))) => .haltMove1 b
        | .inr (.inr (.inr (.inr (.inr (⟨1, _⟩, b))))) => .haltMove2 b
        | .inr (.inr (.inr (.inr (.inr (⟨2, _⟩, b))))) => .haltWrite b
      invFun := fun s => match s with
        | .start => .inl ⟨0, by decide⟩
        | .startToNeg => .inl ⟨1, by decide⟩
        | .initToZero1 => .inl ⟨2, by decide⟩
        | .initToZero2 => .inl ⟨3, by decide⟩
        | .loadDoneWalkLeft => .inl ⟨4, by decide⟩
        | .halt => .inl ⟨5, by decide⟩
        | .loadRead i => .inr (.inl (⟨0, by decide⟩, i))
        | .loadWalkLeft i => .inr (.inl (⟨1, by decide⟩, i))
        | .loadBack1 i => .inr (.inl (⟨2, by decide⟩, i))
        | .loadBack2 i => .inr (.inl (⟨3, by decide⟩, i))
        | .loadScanRight i => .inr (.inl (⟨4, by decide⟩, i))
        | .symRead0 q => .inr (.inr (.inl (q, none)))
        | .symRead1 q b => .inr (.inr (.inl (q, some b)))
        | .symWrite0 t b d => .inr (.inr (.inr (.inl (t, b, d))))
        | .symStepL t => .inr (.inr (.inr (.inr (.inl (t, false)))))
        | .symStepR t => .inr (.inr (.inr (.inr (.inl (t, true)))))
        | .haltMove1 b => .inr (.inr (.inr (.inr (.inr (⟨0, by decide⟩, b)))))
        | .haltMove2 b => .inr (.inr (.inr (.inr (.inr (⟨1, by decide⟩, b)))))
        | .haltWrite b => .inr (.inr (.inr (.inr (.inr (⟨2, by decide⟩, b)))))
      left_inv := fun x => by
        rcases x with k | ⟨k, i⟩ | ⟨q, ob⟩ | ⟨t, b, d⟩ | ⟨t, b⟩ | ⟨k, b⟩
        · fin_cases k <;> rfl
        · fin_cases k <;> rfl
        · cases ob <;> rfl
        · rfl
        · cases b <;> rfl
        · fin_cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Logical 4-symbol transition function for `P : RegProg K`. -/
def symTrans {K : ℕ} (P : RegProg K) (q : SymState K P.numInstr) (s : Sym) :
    SymTarget K P.numInstr × Sym × SymDir :=
  match q with
  | .initWall => (.sym (.initSep ⟨K, Nat.lt_succ_self K⟩), .wall, .left)
  | .initSep rem =>
      match hrem : rem.1 with
      | 0 => (.sym .initHome, s, .right)
      | k + 1 => (.sym (.initSep ⟨k, by have := rem.2; omega⟩), .sep, .left)
  | .initHome =>
      if s = .wall then (.initDone, .wall, .stay)
      else (.sym .initHome, s, .right)
  | .incStart ret r =>
      (.sym (.incSeek ret r), s, .left)
  | .incSeek ret rem =>
      match hrem : rem.1 with
      | 0 => (.sym (.incShift ret .one), s, .stay)
      | k + 1 =>
          if s = .sep then (.sym (.incSeek ret ⟨k, by have := rem.2; omega⟩), .sep, .left)
          else (.sym (.incSeek ret rem), s, .left)
  | .incShift ret carry =>
      if s = .blank then (.sym (.retHome ret), carry, .right)
      else (.sym (.incShift ret s), carry, .left)
  | .decSeek z p rem =>
      match hrem : rem.1 with
      | 0 =>
          if s = .one then (.sym (.decScanEnd p), .blank, .left)
          else (.sym (.retHome (.fromProg z)), s, .right)
      | k + 1 =>
          if s = .sep then (.sym (.decSeek z p ⟨k, by have := rem.2; omega⟩), .sep, .left)
          else (.sym (.decSeek z p rem), s, .left)
  | .decScanEnd p =>
      if s = .blank then (.sym (.decShift p .blank), .blank, .right)
      else (.sym (.decScanEnd p), s, .left)
  | .decShift p carry =>
      if s = .blank then (.sym (.retHome (.fromProg p)), carry, .right)
      else (.sym (.decShift p s), carry, .right)
  | .retHome ret =>
      if s = .wall then
        (match ret with
         | .fromLoad i => .loadIncDone i
         | .fromProg next => .sym (.exec next), .wall, .stay)
      else (.sym (.retHome ret), s, .right)
  | .exec pc =>
      match P.code pc with
      | .inc r next => (.sym (.incSeek (.fromProg next) r), s, .left)
      | .decj r z p => (.sym (.decSeek z p r), s, .left)
      | .halt out => (.progHalt out, s, .stay)

def targetToMState {K L : ℕ} : SymTarget K L → MState K L
  | .sym q => .symRead0 q
  | .initDone => .initToZero1
  | .loadIncDone i => .loadBack1 i
  | .progHalt out => .haltMove1 out

/-- Physical binary transition function implementing input loading + `symTrans P`. -/
def compileBinTM {K : ℕ} (P : RegProg K) (hK : 7 ≤ K) : BinTM (MState K P.numInstr) where
  start := .start
  halt := .halt
  h_ne := fun h => by cases h
  trans := fun st b =>
    match st with
    | .start => (.startToNeg, b, false)
    | .startToNeg => (.symRead0 .initWall, b, false)
    | .initToZero1 => (.initToZero2, b, true)
    | .initToZero2 => (.loadRead ⟨0, by decide⟩, b, true)
    | .loadRead i =>
        if b then
          (.loadWalkLeft i, false, false)
        else
          if h : i.1 < 6 then
            (.loadRead ⟨i.1 + 1, by omega⟩, true, true)
          else
            (.loadDoneWalkLeft, true, false)
    | .loadWalkLeft i =>
        if b then (.loadWalkLeft i, true, false)
        else (.symRead0 (.incStart (.fromLoad i) ⟨i.1, by omega⟩), false, false)
    | .loadBack1 i => (.loadBack2 i, b, true)
    | .loadBack2 i => (.loadScanRight i, b, true)
    | .loadScanRight i =>
        if b then (.loadScanRight i, true, true)
        else (.loadRead i, true, true)
    | .loadDoneWalkLeft =>
        if b then (.loadDoneWalkLeft, true, false)
        else (.symRead0 (.exec ⟨0, P.hpos⟩), false, false)
    | .symRead0 q => (.symRead1 q b, b, false)
    | .symRead1 q b0 =>
        let res := symTrans P q (symOfBits b0 b)
        (.symWrite0 res.1 (symBit0 res.2.1) res.2.2, symBit1 res.2.1, true)
    | .symWrite0 t b0' d =>
        match d with
        | .left  => (.symStepL t, b0', false)
        | .right => (.symStepR t, b0', true)
        | .stay  => (.symStepR t, b0', false)
    | .symStepL t => (targetToMState t, b, false)
    | .symStepR t => (targetToMState t, b, true)
    | .haltMove1 out => (.haltMove2 out, b, true)
    | .haltMove2 out => (.haltWrite out, b, true)
    | .haltWrite out => (.halt, out, true)
    | .halt => (.halt, b, true)

/-! ### 6. Four-Step Logical Simulation Lemma -/

def nextLogPos (j : ℕ) : SymDir → ℕ
  | .left  => j + 1
  | .right => j - 1
  | .stay  => j

lemma symStep_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (q : SymState K P.numInstr) (j : ℕ) (tape : ℤ → Bool) (cells : ℕ → Sym)
    (hm : TapeMatches tape cells)
    (hdir : (symTrans P q (cells j)).2.2 = .right → 0 < j) :
    let res := symTrans P q (cells j)
    BinReaches (compileBinTM P hK)
      (.symRead0 q, phys0 j, tape)
      (targetToMState res.1, phys0 (nextLogPos j res.2.2), tapeWriteSym tape j res.2.1) := by
  intro res
  set M := compileBinTM P hK
  have hb0 : tape (phys0 j) = symBit0 (cells j) := (hm j).1
  have hb1 : tape (phys1 j) = symBit1 (cells j) := (hm j).2
  have h1 : binStep M (.symRead0 q, phys0 j, tape) = (.symRead1 q (symBit0 (cells j)), phys1 j, tape) := by
    have hpos : phys0 j - 1 = phys1 j := by unfold phys0 phys1; omega
    have ht : (fun p => if p = phys0 j then tape (phys0 j) else tape p) = tape := by
      funext p; by_cases hp : p = phys0 j <;> simp [hp]
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, hb0, hpos]
    congr 2
    funext p
    by_cases hp : p = phys0 j
    · subst hp; simp [hb0]
    · simp [hp]
  set tape1 : ℤ → Bool := fun p => if p = phys1 j then symBit1 res.2.1 else tape p
  have h2 : binStep M (.symRead1 q (symBit0 (cells j)), phys1 j, tape) =
      (.symWrite0 res.1 (symBit0 res.2.1) res.2.2, phys0 j, tape1) := by
    have hpos : phys1 j + 1 = phys0 j := by unfold phys0 phys1; omega
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hb1, symOfBits_symBit, hpos]
    rfl
  set tape2 : ℤ → Bool := fun p => if p = phys0 j then symBit0 res.2.1 else tape1 p
  have htape2 : tape2 = tapeWriteSym tape j res.2.1 := by
    funext p
    simp [tape2, tape1, tapeWriteSym]
  refine BinReaches.step_trans h1 (BinReaches.step_trans h2 ?_)
  cases hd : res.2.2 with
  | left =>
    have h3 : binStep M (.symWrite0 res.1 (symBit0 res.2.1) .left, phys0 j, tape1) =
        (.symStepL res.1, phys1 j, tapeWriteSym tape j res.2.1) := by
      have hpos : phys0 j - 1 = phys1 j := by unfold phys0 phys1; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, hpos]
      congr 2
    have h4 : binStep M (.symStepL res.1, phys1 j, tapeWriteSym tape j res.2.1) =
        (targetToMState res.1, phys0 (j + 1), tapeWriteSym tape j res.2.1) := by
      have hpos : phys1 j - 1 = phys0 (j + 1) := by unfold phys0 phys1; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, hpos]
      congr 2
      funext p; by_cases hp : p = phys1 j <;> simp [hp]
    exact BinReaches.step_trans h3 (BinReaches.step h4)
  | stay =>
    have h3 : binStep M (.symWrite0 res.1 (symBit0 res.2.1) .stay, phys0 j, tape1) =
        (.symStepR res.1, phys1 j, tapeWriteSym tape j res.2.1) := by
      have hpos : phys0 j - 1 = phys1 j := by unfold phys0 phys1; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, hpos]
      congr 2
    have h4 : binStep M (.symStepR res.1, phys1 j, tapeWriteSym tape j res.2.1) =
        (targetToMState res.1, phys0 j, tapeWriteSym tape j res.2.1) := by
      have hpos : phys1 j + 1 = phys0 j := by unfold phys0 phys1; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hpos]
      congr 2
      funext p; by_cases hp : p = phys1 j <;> simp [hp]
    exact BinReaches.step_trans h3 (BinReaches.step h4)
  | right =>
    have hj : 0 < j := hdir hd
    have hpos3 : phys0 j + 1 = phys1 (j - 1) := by unfold phys0 phys1; omega
    have hpos4 : phys1 (j - 1) + 1 = phys0 (j - 1) := by unfold phys0 phys1; omega
    have h3 : binStep M (.symWrite0 res.1 (symBit0 res.2.1) .right, phys0 j, tape1) =
        (.symStepR res.1, phys1 (j - 1), tapeWriteSym tape j res.2.1) := by
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hpos3]
      congr 2
    have h4 : binStep M (.symStepR res.1, phys1 (j - 1), tapeWriteSym tape j res.2.1) =
        (targetToMState res.1, phys0 (j - 1), tapeWriteSym tape j res.2.1) := by
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hpos4]
      congr 2
      funext p; by_cases hp : p = phys1 (j - 1) <;> simp [hp]
    exact BinReaches.step_trans h3 (BinReaches.step h4)

/-- Convenience wrapper when a logical step does not modify the cell symbol. -/
lemma symStep_reaches_keep {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (q : SymState K P.numInstr) (j : ℕ) (tape : ℤ → Bool) (cells : ℕ → Sym)
    (hm : TapeMatches tape cells)
    (hkeep : (symTrans P q (cells j)).2.1 = cells j)
    (hdir : (symTrans P q (cells j)).2.2 = .right → 0 < j) :
    BinReaches (compileBinTM P hK)
      (.symRead0 q, phys0 j, tape)
      (targetToMState (symTrans P q (cells j)).1,
        phys0 (nextLogPos j (symTrans P q (cells j)).2.2), tape) := by
  have h := symStep_reaches P hK q j tape cells hm hdir
  have htw : tapeWriteSym tape j (symTrans P q (cells j)).2.1 = tape := by
    funext p
    by_cases hp0 : p = phys0 j
    · subst hp0; simp [tapeWriteSym, hkeep, (hm j).1]
    · by_cases hp1 : p = phys1 j
      · subst hp1; simp [tapeWriteSym, hp0, hkeep, (hm j).2]
      · simp [tapeWriteSym, hp0, hp1]
  simpa only [htw] using h

/-! ### 7. Logical Subroutines: Return Home, Init, Inc, Decj -/

lemma retHome_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (ret : IncRet P.numInstr) (L : List Sym) (j : ℕ) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (Sym.wall :: L)))
    (hnowall : ∀ s ∈ L, s ≠ Sym.wall) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.retHome ret), phys0 j, tape)
      (targetToMState (match ret with | .fromLoad i => .loadIncDone i | .fromProg n => .sym (.exec n)),
        phys0 0, tape) := by
  induction j with
  | zero =>
    have hc0 : listToCells (Sym.wall :: L) 0 = Sym.wall := listToCells_lt (by simp)
    have hstep := symStep_reaches_keep P hK (.retHome ret) 0 tape (listToCells (Sym.wall :: L)) hm
      (by simp [symTrans, hc0]) (by simp [symTrans, hc0])
    simpa [symTrans, hc0, nextLogPos] using hstep
  | succ j ih =>
    have hne : listToCells (Sym.wall :: L) (j + 1) ≠ Sym.wall := by
      by_cases hlt : j < L.length
      · have hlt' : j + 1 < (Sym.wall :: L).length := by simp; omega
        rw [listToCells_lt hlt']
        exact hnowall _ (List.getElem_mem hlt)
      · have hge : (Sym.wall :: L).length ≤ j + 1 := by simp; omega
        rw [listToCells_ge hge]; decide
    have hstep := symStep_reaches_keep P hK (.retHome ret) (j + 1) tape
      (listToCells (Sym.wall :: L)) hm
      (by simp [symTrans, hne]) (by intro _; omega)
    simp only [symTrans, hne, ↓reduceIte, targetToMState, nextLogPos, Nat.add_sub_cancel] at hstep
    exact hstep.trans ih

lemma initHome_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (L : List Sym) (j : ℕ) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (Sym.wall :: L)))
    (hnowall : ∀ s ∈ L, s ≠ Sym.wall) :
    BinReaches (compileBinTM P hK)
      (.symRead0 .initHome, phys0 j, tape)
      (.initToZero1, phys0 0, tape) := by
  induction j with
  | zero =>
    have hc0 : listToCells (Sym.wall :: L) 0 = Sym.wall := listToCells_lt (by simp)
    have hstep := symStep_reaches_keep P hK .initHome 0 tape (listToCells (Sym.wall :: L)) hm
      (by simp [symTrans, hc0]) (by simp [symTrans, hc0])
    simpa [symTrans, hc0, targetToMState, nextLogPos] using hstep
  | succ j ih =>
    have hne : listToCells (Sym.wall :: L) (j + 1) ≠ Sym.wall := by
      by_cases hlt : j < L.length
      · have hlt' : j + 1 < (Sym.wall :: L).length := by simp; omega
        rw [listToCells_lt hlt']
        exact hnowall _ (List.getElem_mem hlt)
      · have hge : (Sym.wall :: L).length ≤ j + 1 := by simp; omega
        rw [listToCells_ge hge]; decide
    have hstep := symStep_reaches_keep P hK .initHome (j + 1) tape
      (listToCells (Sym.wall :: L)) hm
      (by simp [symTrans, hne]) (by intro _; omega)
    simp only [symTrans, hne, ↓reduceIte, targetToMState, nextLogPos, Nat.add_sub_cancel] at hstep
    exact hstep.trans ih

lemma initSep_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (n : ℕ) (hn : n ≤ K) (L : List Sym) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells L)) (hposL : 0 < L.length) :
    ∃ tape' : ℤ → Bool,
      (∀ p : ℤ, -1 ≤ p → tape' p = tape p) ∧
      TapeMatches tape' (listToCells (L ++ List.replicate n Sym.sep)) ∧
      BinReaches (compileBinTM P hK)
        (.symRead0 (.initSep ⟨n, by omega⟩), phys0 L.length, tape)
        (.symRead0 .initHome, phys0 (L.length + n - 1), tape') := by
  induction n generalizing L tape with
  | zero =>
    have hstep := symStep_reaches_keep P hK (.initSep ⟨0, by omega⟩) L.length tape
      (listToCells L) hm (by simp [symTrans]) (by intro _; exact hposL)
    simp only [symTrans, targetToMState, nextLogPos] at hstep
    exact ⟨tape, fun _ _ => rfl, by simpa using hm, hstep⟩
  | succ n ih =>
    have hstep := symStep_reaches P hK (.initSep ⟨n + 1, by omega⟩) L.length tape
      (listToCells L) hm (by simp [symTrans])
    simp only [symTrans, targetToMState, nextLogPos] at hstep
    set tape1 := tapeWriteSym tape L.length Sym.sep
    have hm1 : TapeMatches tape1 (listToCells (L ++ [Sym.sep])) := by
      rw [← listToCells_update_append]
      exact tapeMatches_writeSym hm L.length Sym.sep
    have hlen1 : (L ++ [Sym.sep]).length = L.length + 1 := by simp
    obtain ⟨tape', hge, hm', hreach⟩ :=
      ih (by omega) (L ++ [Sym.sep]) tape1 hm1 (by omega)
    rw [hlen1] at hreach
    have heqList : (L ++ [Sym.sep]) ++ List.replicate n Sym.sep =
        L ++ List.replicate (n + 1) Sym.sep := by
      simp [List.replicate_succ, List.append_assoc]
    have hidx : L.length + 1 + n - 1 = L.length + (n + 1) - 1 := by omega
    rw [heqList] at hm'
    rw [hidx] at hreach
    refine ⟨tape', fun p hp => ?_, hm', hstep.trans hreach⟩
    rw [hge p hp]; exact tapeWriteSym_ge_neg1 tape L.length Sym.sep hp

lemma initTape_phase1 {K : ℕ} (P : RegProg K) (hK : 7 ≤ K) (tape : ℤ → Bool)
    (hneg : ∀ p : ℤ, p ≤ -2 → tape p = false) :
    ∃ tape' : ℤ → Bool,
      (∀ p : ℤ, -1 ≤ p → tape' p = tape p) ∧
      TapeMatches tape' (listToCells (encodeRegsList (fun _ : Fin K => 0))) ∧
      BinReaches (compileBinTM P hK)
        (.symRead0 .initWall, phys0 0, tape)
        (.initToZero1, phys0 0, tape') := by
  have hm0 : TapeMatches tape (listToCells []) := by
    intro j
    refine ⟨?_, ?_⟩
    · simp [listToCells, symBit0, hneg (phys0 j) (phys0_le j)]
    · simp [listToCells, symBit1, hneg (phys1 j) (by have := phys1_le j; omega)]
  have hwall := symStep_reaches P hK .initWall 0 tape (listToCells []) hm0 (by simp [symTrans])
  simp only [symTrans, targetToMState, nextLogPos] at hwall
  set tape1 := tapeWriteSym tape 0 Sym.wall
  have hm1 : TapeMatches tape1 (listToCells [Sym.wall]) := by
    have hupd : Function.update (listToCells []) 0 Sym.wall = listToCells [Sym.wall] :=
      listToCells_update_append (L := []) Sym.wall
    rw [← hupd]
    exact tapeMatches_writeSym hm0 0 Sym.wall
  obtain ⟨tape', hge, hm', hsep⟩ := initSep_reaches P hK K le_rfl [Sym.wall] tape1 hm1 (by simp)
  have hlist : [Sym.wall] ++ List.replicate K Sym.sep =
      encodeRegsList (fun _ : Fin K => 0) := by
    rw [encodeRegsList_zero]; rfl
  rw [hlist] at hm'
  have hhome := initHome_reaches P hK (List.replicate K Sym.sep) (1 + K - 1) tape'
    (by simpa [encodeRegsList_zero] using hm')
    (fun s hs => by simp only [List.mem_replicate] at hs; rw [hs.2]; decide)
  refine ⟨tape', fun p hp => ?_, hm', hwall.trans (hsep.trans hhome)⟩
  rw [hge p hp]; exact tapeWriteSym_ge_neg1 tape 0 Sym.wall hp

/-- Helper: `incSeek` with `rem = k + 1` walks across `v` copies of `Sym.one` unchanged. -/
lemma incSeek_ones {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (ret : IncRet P.numInstr) (pre suf : List Sym) (v k : ℕ) (hk : k + 1 < K)
    (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ List.replicate v Sym.one ++ suf))) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.incSeek ret ⟨k + 1, hk⟩), phys0 pre.length, tape)
      (.symRead0 (.incSeek ret ⟨k + 1, hk⟩), phys0 (pre.length + v), tape) := by
  induction v generalizing pre with
  | zero =>
    simpa using BinReaches.refl (compileBinTM P hK) _
  | succ v ih =>
    have hrep : pre ++ List.replicate (v + 1) Sym.one ++ suf =
        (pre ++ [Sym.one]) ++ List.replicate v Sym.one ++ suf := by
      simp [List.replicate_succ, List.append_assoc]
    have hlt : pre.length < (pre ++ List.replicate (v + 1) Sym.one ++ suf).length := by
      simp
    have hcell : listToCells (pre ++ List.replicate (v + 1) Sym.one ++ suf) pre.length = Sym.one := by
      rw [listToCells_lt hlt]
      simp [List.replicate_succ, List.append_assoc]
    have hne : Sym.one ≠ Sym.sep := by decide
    have hstep := symStep_reaches_keep P hK (.incSeek ret ⟨k + 1, hk⟩) pre.length tape
      (listToCells (pre ++ List.replicate (v + 1) Sym.one ++ suf)) hm
      (by rw [hcell]; simp [symTrans, hne]) (by rw [hcell]; simp [symTrans, hne])
    rw [hcell] at hstep
    simp only [symTrans, hne, ↓reduceIte, targetToMState, nextLogPos] at hstep
    have hih := ih (pre ++ [Sym.one]) (by simpa [hrep] using hm)
    have hlen : (pre ++ [Sym.one]).length = pre.length + 1 := by simp
    have hidx : pre.length + 1 + v = pre.length + (v + 1) := by omega
    rw [hlen, hidx] at hih
    exact hstep.trans hih

/-- `incSeek` crosses `vals.flatMap regSeg` with `rem = vals.length` and lands at the start of the target register. -/
lemma incSeek_segs {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (ret : IncRet P.numInstr) (pre suf : List Sym) (vals : List ℕ) (hlen : vals.length < K)
    (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ vals.flatMap regSeg ++ suf))) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.incSeek ret ⟨vals.length, hlen⟩), phys0 pre.length, tape)
      (.symRead0 (.incShift ret .one), phys0 (pre.length + (vals.flatMap regSeg).length), tape) := by
  induction vals generalizing pre with
  | nil =>
    have hstep := symStep_reaches_keep P hK (.incSeek ret ⟨0, hlen⟩) pre.length tape
      (listToCells (pre ++ [] ++ suf)) hm (by simp [symTrans]) (by simp [symTrans])
    simpa [symTrans, targetToMState, nextLogPos] using hstep
  | cons v rest ih =>
    have hre1 : pre ++ (v :: rest).flatMap regSeg ++ suf =
        pre ++ List.replicate v Sym.one ++ ([Sym.sep] ++ rest.flatMap regSeg ++ suf) := by
      simp [List.flatMap_cons, regSeg, List.append_assoc]
    have h1 := incSeek_ones P hK ret pre ([Sym.sep] ++ rest.flatMap regSeg ++ suf)
      v rest.length (by simpa using hlen) tape (by rw [← hre1]; exact hm)
    set pre1 := pre ++ List.replicate v Sym.one
    have hre2 : pre ++ (v :: rest).flatMap regSeg ++ suf =
        pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf)) := by
      simp [pre1, List.flatMap_cons, regSeg, List.append_assoc]
    have hlen1 : pre1.length = pre.length + v := by simp [pre1]
    have hlt : pre1.length < (pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf))).length := by
      simp
    have hcell : listToCells (pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf))) pre1.length = Sym.sep := by
      rw [listToCells_lt hlt]
      simp
    have hstep := symStep_reaches_keep P hK (.incSeek ret ⟨rest.length + 1, by simpa using hlen⟩)
      pre1.length tape (listToCells (pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf))))
      (by rw [← hre2]; exact hm) (by rw [hcell]; simp [symTrans]) (by rw [hcell]; simp [symTrans])
    rw [hcell] at hstep
    simp only [symTrans, ↓reduceIte, targetToMState, nextLogPos] at hstep
    rw [hlen1] at hstep
    set pre2 := pre1 ++ [Sym.sep]
    have hre3 : pre ++ (v :: rest).flatMap regSeg ++ suf =
        pre2 ++ rest.flatMap regSeg ++ suf := by
      simp [pre2, pre1, List.flatMap_cons, regSeg, List.append_assoc]
    have hih := ih pre2 (by simp at hlen; omega) (by rw [← hre3]; exact hm)
    have hlen2 : pre2.length = pre.length + v + 1 := by simp [pre2, pre1]; omega
    have hidx : pre.length + v + 1 + (rest.flatMap regSeg).length =
        pre.length + ((v :: rest).flatMap regSeg).length := by
      simp [List.flatMap_cons, regSeg]; omega
    rw [hlen2, hidx] at hih
    exact h1.trans (hstep.trans hih)

/-- `incShift` inserts `carry` before `suf` (which has no `blank`s), shifting `suf` left by 1 cell. -/
lemma incShift_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (ret : IncRet P.numInstr) (pre suf : List Sym) (carry : Sym) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ suf)))
    (hnoblank : ∀ s ∈ suf, s ≠ Sym.blank)
    (hposPre : 0 < pre.length) :
    ∃ tape' : ℤ → Bool,
      (∀ p : ℤ, -1 ≤ p → tape' p = tape p) ∧
      TapeMatches tape' (listToCells (pre ++ carry :: suf)) ∧
      BinReaches (compileBinTM P hK)
        (.symRead0 (.incShift ret carry), phys0 pre.length, tape)
        (.symRead0 (.retHome ret), phys0 (pre.length + suf.length - 1), tape') := by
  induction suf generalizing pre carry tape with
  | nil =>
    have hcell : listToCells (pre ++ []) pre.length = Sym.blank := by
      simpa using listToCells_ge (L := pre) le_rfl
    have hstep := symStep_reaches P hK (.incShift ret carry) pre.length tape
      (listToCells (pre ++ [])) hm (by rw [hcell]; simp [symTrans]; exact hposPre)
    rw [hcell] at hstep
    simp only [symTrans, ↓reduceIte, targetToMState, nextLogPos] at hstep
    set tape' := tapeWriteSym tape pre.length carry
    have hm' : TapeMatches tape' (listToCells (pre ++ [carry])) := by
      rw [← listToCells_update_append]
      have hm0 : TapeMatches tape (listToCells pre) := by simpa using hm
      exact tapeMatches_writeSym hm0 pre.length carry
    exact ⟨tape', fun p hp => tapeWriteSym_ge_neg1 tape pre.length carry hp, hm', by simpa using hstep⟩
  | cons a rest ih =>
    have hlt : pre.length < (pre ++ (a :: rest)).length := by simp
    have hcell : listToCells (pre ++ (a :: rest)) pre.length = a := by
      rw [listToCells_lt hlt]; simp
    have ha : a ≠ Sym.blank := hnoblank a (by simp)
    have hstep := symStep_reaches P hK (.incShift ret carry) pre.length tape
      (listToCells (pre ++ (a :: rest))) hm (by rw [hcell]; simp [symTrans, ha])
    rw [hcell] at hstep
    simp only [symTrans, ha, ↓reduceIte, targetToMState, nextLogPos] at hstep
    set tape1 := tapeWriteSym tape pre.length carry
    have hset : (pre ++ (a :: rest)).set pre.length carry = (pre ++ [carry]) ++ rest := by
      simp [List.set_append_right]
    have hm1 : TapeMatches tape1 (listToCells ((pre ++ [carry]) ++ rest)) := by
      rw [← hset, ← listToCells_update_eq hlt carry]
      exact tapeMatches_writeSym hm pre.length carry
    obtain ⟨tape', hge, hm', hreach⟩ :=
      ih (pre ++ [carry]) a tape1 hm1 (fun s hs => hnoblank s (by simp [hs])) (by simp)
    have hlen1 : (pre ++ [carry]).length = pre.length + 1 := by simp
    have hidx : pre.length + 1 + rest.length - 1 = pre.length + (a :: rest).length - 1 := by
      simp
    have hlist : (pre ++ [carry]) ++ a :: rest = pre ++ carry :: a :: rest := by
      simp [List.append_assoc]
    rw [hlist] at hm'
    rw [hlen1, hidx] at hreach
    refine ⟨tape', fun p hp => ?_, hm', hstep.trans hreach⟩
    rw [hge p hp]; exact tapeWriteSym_ge_neg1 tape pre.length carry hp

/-- Complete `inc` subroutine starting at `phys0 0` (via `incSeek` at `phys0 1`) and returning to `phys0 0`. -/
lemma inc_subroutine_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (ret : IncRet P.numInstr) (r : Fin K) (regs : Fin K → ℕ) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (encodeRegsList regs))) :
    ∃ tape' : ℤ → Bool,
      (∀ p : ℤ, -1 ≤ p → tape' p = tape p) ∧
      TapeMatches tape' (listToCells (encodeRegsList (Function.update regs r (regs r + 1)))) ∧
      BinReaches (compileBinTM P hK)
        (.symRead0 (.incSeek ret r), phys0 1, tape)
        (targetToMState (match ret with | .fromLoad i => .loadIncDone i | .fromProg n => .sym (.exec n)),
          phys0 0, tape') := by
  set vals : List ℕ := ((List.finRange K).take r.1).map regs
  have hvals_len : vals.length = r.1 := by
    simp [vals, List.length_take, List.length_finRange]
  have hvals_flat : vals.flatMap regSeg = prefixSyms regs r := by
    dsimp [vals, prefixSyms]
    rw [List.flatMap_map]
  set suf := regSeg (regs r) ++ suffixSyms regs r
  have hsplit : encodeRegsList regs = [Sym.wall] ++ vals.flatMap regSeg ++ suf := by
    rw [encodeRegsList_split regs r, hvals_flat]
    simp [suf, List.append_assoc]
  have hseek := incSeek_segs P hK ret [Sym.wall] suf vals (by rw [hvals_len]; exact r.2)
    tape (by rw [← hsplit]; exact hm)
  have hfin : (⟨vals.length, by rw [hvals_len]; exact r.2⟩ : Fin K) = r := Fin.ext hvals_len
  rw [hfin] at hseek
  simp only [List.length_singleton, hvals_flat] at hseek
  set preFull := [Sym.wall] ++ prefixSyms regs r
  have hlenFull : preFull.length = 1 + (prefixSyms regs r).length := by simp [preFull]; omega
  have hsplit2 : encodeRegsList regs = preFull ++ suf := by
    rw [hsplit, hvals_flat]
  have hsuf_noblank : ∀ s ∈ suf, s ≠ Sym.blank := by
    intro s hs
    simp only [suf, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact (regSeg_no_blank_wall (regs r) s h1).1
    · exact (flatMap_regSeg_no_blank_wall regs _ s h2).1
  obtain ⟨tape', hge, hm', hshift⟩ :=
    incShift_reaches P hK ret preFull suf Sym.one tape (by rw [← hsplit2]; exact hm)
      hsuf_noblank (by simp [preFull])
  rw [hlenFull] at hshift
  have hupd : preFull ++ Sym.one :: suf =
      encodeRegsList (Function.update regs r (regs r + 1)) := by
    rw [encodeRegsList_update]
    simp [preFull, suf, regSeg, List.replicate_succ, List.append_assoc]
  rw [hupd] at hm'
  have hnowall : ∀ s ∈ (List.finRange K).flatMap (fun i => regSeg (Function.update regs r (regs r + 1) i)),
      s ≠ Sym.wall :=
    fun s hs => (flatMap_regSeg_no_blank_wall _ _ s hs).2
  have hhome := retHome_reaches P hK ret _ (1 + (prefixSyms regs r).length + suf.length - 1)
    tape' (by simpa [encodeRegsList] using hm') hnowall
  exact ⟨tape', hge, hm', hseek.trans (hshift.trans hhome)⟩

/-- Helper: `decSeek` with `rem = k + 1` walks across `v` copies of `Sym.one` unchanged. -/
lemma decSeek_ones {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (z p : Fin P.numInstr) (pre suf : List Sym) (v k : ℕ) (hk : k + 1 < K)
    (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ List.replicate v Sym.one ++ suf))) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.decSeek z p ⟨k + 1, hk⟩), phys0 pre.length, tape)
      (.symRead0 (.decSeek z p ⟨k + 1, hk⟩), phys0 (pre.length + v), tape) := by
  induction v generalizing pre with
  | zero =>
    simpa using BinReaches.refl (compileBinTM P hK) _
  | succ v ih =>
    have hrep : pre ++ List.replicate (v + 1) Sym.one ++ suf =
        (pre ++ [Sym.one]) ++ List.replicate v Sym.one ++ suf := by
      simp [List.replicate_succ, List.append_assoc]
    have hlt : pre.length < (pre ++ List.replicate (v + 1) Sym.one ++ suf).length := by
      simp
    have hcell : listToCells (pre ++ List.replicate (v + 1) Sym.one ++ suf) pre.length = Sym.one := by
      rw [listToCells_lt hlt]
      simp [List.replicate_succ, List.append_assoc]
    have hne : Sym.one ≠ Sym.sep := by decide
    have hstep := symStep_reaches_keep P hK (.decSeek z p ⟨k + 1, hk⟩) pre.length tape
      (listToCells (pre ++ List.replicate (v + 1) Sym.one ++ suf)) hm
      (by rw [hcell]; simp [symTrans, hne]) (by rw [hcell]; simp [symTrans, hne])
    rw [hcell] at hstep
    simp only [symTrans, hne, ↓reduceIte, targetToMState, nextLogPos] at hstep
    have hih := ih (pre ++ [Sym.one]) (by rw [← hrep]; exact hm)
    have hlen : (pre ++ [Sym.one]).length = pre.length + 1 := by simp
    have hidx : pre.length + 1 + v = pre.length + (v + 1) := by omega
    rw [hlen, hidx] at hih
    exact hstep.trans hih

/-- `decSeek` crosses `vals.flatMap regSeg` with `rem = vals.length` and lands at `decSeek z p 0`. -/
lemma decSeek_segs {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (z p : Fin P.numInstr) (pre suf : List Sym) (vals : List ℕ) (hlen : vals.length < K)
    (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ vals.flatMap regSeg ++ suf))) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.decSeek z p ⟨vals.length, hlen⟩), phys0 pre.length, tape)
      (.symRead0 (.decSeek z p ⟨0, by omega⟩), phys0 (pre.length + (vals.flatMap regSeg).length), tape) := by
  induction vals generalizing pre with
  | nil =>
    simpa using BinReaches.refl (compileBinTM P hK) _
  | cons v rest ih =>
    have hre1 : pre ++ (v :: rest).flatMap regSeg ++ suf =
        pre ++ List.replicate v Sym.one ++ ([Sym.sep] ++ rest.flatMap regSeg ++ suf) := by
      simp [List.flatMap_cons, regSeg, List.append_assoc]
    have h1 := decSeek_ones P hK z p pre ([Sym.sep] ++ rest.flatMap regSeg ++ suf)
      v rest.length (by simpa using hlen) tape (by rw [← hre1]; exact hm)
    set pre1 := pre ++ List.replicate v Sym.one
    have hre2 : pre ++ (v :: rest).flatMap regSeg ++ suf =
        pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf)) := by
      simp [pre1, List.flatMap_cons, regSeg, List.append_assoc]
    have hlen1 : pre1.length = pre.length + v := by simp [pre1]
    have hlt : pre1.length < (pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf))).length := by
      simp
    have hcell : listToCells (pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf))) pre1.length = Sym.sep := by
      rw [listToCells_lt hlt]; simp
    have hstep := symStep_reaches_keep P hK (.decSeek z p ⟨rest.length + 1, by simpa using hlen⟩)
      pre1.length tape (listToCells (pre1 ++ (Sym.sep :: (rest.flatMap regSeg ++ suf))))
      (by rw [← hre2]; exact hm) (by rw [hcell]; simp [symTrans]) (by rw [hcell]; simp [symTrans])
    rw [hcell] at hstep
    simp only [symTrans, ↓reduceIte, targetToMState, nextLogPos] at hstep
    rw [hlen1] at hstep
    set pre2 := pre1 ++ [Sym.sep]
    have hre3 : pre ++ (v :: rest).flatMap regSeg ++ suf =
        pre2 ++ rest.flatMap regSeg ++ suf := by
      simp [pre2, pre1, List.flatMap_cons, regSeg, List.append_assoc]
    have hih := ih pre2 (by simp at hlen; omega) (by rw [← hre3]; exact hm)
    have hlen2 : pre2.length = pre.length + v + 1 := by simp [pre2, pre1]; omega
    have hidx : pre.length + v + 1 + (rest.flatMap regSeg).length =
        pre.length + ((v :: rest).flatMap regSeg).length := by
      simp [List.flatMap_cons, regSeg]; omega
    rw [hlen2, hidx] at hih
    exact h1.trans (hstep.trans hih)

/-- `decScanEnd` scans left over non-blank `suf` and turns back onto the last element of `pre ++ suf`. -/
lemma decScanEnd_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (p : Fin P.numInstr) (pre suf : List Sym) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ suf)))
    (hnoblank : ∀ s ∈ suf, s ≠ Sym.blank) (hposPre : 0 < pre.length) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.decScanEnd p), phys0 pre.length, tape)
      (.symRead0 (.decShift p .blank), phys0 (pre.length + suf.length - 1), tape) := by
  induction suf generalizing pre with
  | nil =>
    have hcell : listToCells (pre ++ []) pre.length = Sym.blank := by
      simpa using listToCells_ge (L := pre) le_rfl
    have hstep := symStep_reaches_keep P hK (.decScanEnd p) pre.length tape
      (listToCells (pre ++ [])) hm (by rw [hcell]; simp [symTrans])
      (by rw [hcell]; simp [symTrans]; exact hposPre)
    rw [hcell] at hstep
    simpa [symTrans, targetToMState, nextLogPos] using hstep
  | cons a rest ih =>
    have hlt : pre.length < (pre ++ (a :: rest)).length := by simp
    have hcell : listToCells (pre ++ (a :: rest)) pre.length = a := by
      rw [listToCells_lt hlt]; simp
    have ha : a ≠ Sym.blank := hnoblank a (by simp)
    have hstep := symStep_reaches_keep P hK (.decScanEnd p) pre.length tape
      (listToCells (pre ++ (a :: rest))) hm (by rw [hcell]; simp [symTrans, ha])
      (by rw [hcell]; simp [symTrans, ha])
    rw [hcell] at hstep
    simp only [symTrans, ha, ↓reduceIte, targetToMState, nextLogPos] at hstep
    have hre : pre ++ (a :: rest) = (pre ++ [a]) ++ rest := by simp [List.append_assoc]
    have hih := ih (pre ++ [a]) (by rw [← hre]; exact hm)
      (fun s hs => hnoblank s (by simp [hs])) (by simp)
    have hlen1 : (pre ++ [a]).length = pre.length + 1 := by simp
    have hidx : pre.length + 1 + rest.length - 1 = pre.length + (a :: rest).length - 1 := by
      simp
    rw [hlen1, hidx] at hih
    exact hstep.trans hih

/-- `decShift` shifts a non-blank list `mid` one step right into the `blank` hole at `pre.length`. -/
lemma decShift_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (p : Fin P.numInstr) (pre mid tail : List Sym) (carry : Sym) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (pre ++ [Sym.blank] ++ mid ++ tail)))
    (hnoblank : ∀ s ∈ mid, s ≠ Sym.blank) (hposPre : 0 < pre.length) :
    ∃ tape' : ℤ → Bool,
      TapeMatches tape' (listToCells (pre ++ mid ++ [carry] ++ tail)) ∧
      BinReaches (compileBinTM P hK)
        (.symRead0 (.decShift p carry), phys0 (pre.length + mid.length), tape)
        (.symRead0 (.retHome (.fromProg p)), phys0 (pre.length - 1), tape') := by
  induction mid using List.reverseRecOn generalizing tail carry tape with
  | nil =>
    have hlt : pre.length < (pre ++ [Sym.blank] ++ [] ++ tail).length := by simp
    have hcell : listToCells (pre ++ [Sym.blank] ++ [] ++ tail) pre.length = Sym.blank := by
      rw [listToCells_lt hlt]; simp [List.append_assoc]
    have hstep := symStep_reaches P hK (.decShift p carry) pre.length tape
      (listToCells (pre ++ [Sym.blank] ++ [] ++ tail)) hm
      (by rw [hcell]; simp [symTrans]; exact hposPre)
    rw [hcell] at hstep
    simp only [symTrans, ↓reduceIte, targetToMState, nextLogPos] at hstep
    set tape' := tapeWriteSym tape pre.length carry
    have hset : (pre ++ [Sym.blank] ++ [] ++ tail).set pre.length carry =
        pre ++ [] ++ [carry] ++ tail := by
      have hre : pre ++ [Sym.blank] ++ [] ++ tail = pre ++ (Sym.blank :: tail) := by
        simp [List.append_assoc]
      rw [hre]
      simp [List.set_append_right]
    have hm' : TapeMatches tape' (listToCells (pre ++ [] ++ [carry] ++ tail)) := by
      rw [← hset, ← listToCells_update_eq hlt carry]
      exact tapeMatches_writeSym hm pre.length carry
    exact ⟨tape', hm', by simpa using hstep⟩
  | append_singleton init a ih =>
    have hpos : pre.length + (init ++ [a]).length = (pre ++ [Sym.blank] ++ init).length := by
      simp
    have hlt : pre.length + (init ++ [a]).length <
        (pre ++ [Sym.blank] ++ (init ++ [a]) ++ tail).length := by
      simp
    have hre : pre ++ [Sym.blank] ++ (init ++ [a]) ++ tail =
        (pre ++ [Sym.blank] ++ init) ++ (a :: tail) := by simp [List.append_assoc]
    have hcell : listToCells (pre ++ [Sym.blank] ++ (init ++ [a]) ++ tail)
        (pre.length + (init ++ [a]).length) = a := by
      rw [listToCells_lt hlt]
      have h1 : (pre ++ [Sym.blank] ++ (init ++ [a]) ++ tail)[pre.length + (init ++ [a]).length] =
          ((pre ++ [Sym.blank] ++ init) ++ (a :: tail))[(pre ++ [Sym.blank] ++ init).length]'(by simp) := by
        simp only [hre, hpos]
      rw [h1]
      simp
    have ha : a ≠ Sym.blank := hnoblank a (by simp)
    have hstep := symStep_reaches P hK (.decShift p carry) (pre.length + (init ++ [a]).length) tape
      (listToCells (pre ++ [Sym.blank] ++ (init ++ [a]) ++ tail)) hm
      (by rw [hcell]; simp [symTrans, ha])
    rw [hcell] at hstep
    simp only [symTrans, ha, ↓reduceIte, targetToMState, nextLogPos] at hstep
    have hidx : pre.length + (init ++ [a]).length - 1 = pre.length + init.length := by
      simp
    rw [hidx] at hstep
    set tape1 := tapeWriteSym tape (pre.length + (init ++ [a]).length) carry
    have hset : (pre ++ [Sym.blank] ++ (init ++ [a]) ++ tail).set
        (pre.length + (init ++ [a]).length) carry =
        pre ++ [Sym.blank] ++ init ++ (carry :: tail) := by
      rw [hre, hpos]
      simp [List.set_append_right]
    have hm1 : TapeMatches tape1 (listToCells (pre ++ [Sym.blank] ++ init ++ (carry :: tail))) := by
      rw [← hset, ← listToCells_update_eq hlt carry]
      exact tapeMatches_writeSym hm (pre.length + (init ++ [a]).length) carry
    obtain ⟨tape', hm', hreach⟩ :=
      ih (carry :: tail) a tape1 hm1 (fun s hs => hnoblank s (by simp [hs]))
    have hlist : pre ++ init ++ [a] ++ (carry :: tail) =
        pre ++ (init ++ [a]) ++ [carry] ++ tail := by
      simp [List.append_assoc]
    rw [hlist] at hm'
    exact ⟨tape', hm', hstep.trans hreach⟩

/-- `decj` when `regs r = 0` preserves registers and jumps to `z`. -/
lemma dec_zero_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (r : Fin K) (z p : Fin P.numInstr) (regs : Fin K → ℕ) (h0 : regs r = 0)
    (tape : ℤ → Bool) (hm : TapeMatches tape (listToCells (encodeRegsList regs))) :
    BinReaches (compileBinTM P hK)
      (.symRead0 (.decSeek z p r), phys0 1, tape)
      (.symRead0 (.exec z), phys0 0, tape) := by
  set vals : List ℕ := ((List.finRange K).take r.1).map regs
  have hvals_len : vals.length = r.1 := by
    simp [vals, List.length_take, List.length_finRange]
  have hvals_flat : vals.flatMap regSeg = prefixSyms regs r := by
    dsimp [vals, prefixSyms]
    rw [List.flatMap_map]
  set suf := regSeg (regs r) ++ suffixSyms regs r
  have hsplit : encodeRegsList regs = [Sym.wall] ++ vals.flatMap regSeg ++ suf := by
    rw [encodeRegsList_split regs r, hvals_flat]; simp [suf, List.append_assoc]
  have hseek := decSeek_segs P hK z p [Sym.wall] suf vals (by rw [hvals_len]; exact r.2)
    tape (by rw [← hsplit]; exact hm)
  have hfin : (⟨vals.length, by rw [hvals_len]; exact r.2⟩ : Fin K) = r := Fin.ext hvals_len
  rw [hfin] at hseek
  simp only [List.length_singleton, hvals_flat] at hseek
  set pos := 1 + (prefixSyms regs r).length
  have hre : encodeRegsList regs = ([Sym.wall] ++ prefixSyms regs r) ++ (Sym.sep :: suffixSyms regs r) := by
    rw [encodeRegsList_split regs r, h0]; simp [regSeg, List.append_assoc]
  have hlenp : ([Sym.wall] ++ prefixSyms regs r).length = pos := by simp [pos]; omega
  have hlt : pos < (encodeRegsList regs).length := by
    rw [hre]; simp [pos]; omega
  have hcell : listToCells (encodeRegsList regs) pos = Sym.sep := by
    rw [listToCells_lt hlt]
    have h1 : (encodeRegsList regs)[pos] =
        (([Sym.wall] ++ prefixSyms regs r) ++ (Sym.sep :: suffixSyms regs r))[([Sym.wall] ++ prefixSyms regs r).length]'(by simp) := by
      simp only [hre, hlenp]
    rw [h1]
    simp
  have hne : Sym.sep ≠ Sym.one := by decide
  have hstep := symStep_reaches_keep P hK (.decSeek z p ⟨0, by omega⟩) pos tape
    (listToCells (encodeRegsList regs)) hm (by rw [hcell]; simp [symTrans, hne])
    (by rw [hcell]; simp [symTrans, hne]; omega)
  rw [hcell] at hstep
  simp only [symTrans, hne, ↓reduceIte, targetToMState, nextLogPos] at hstep
  have hnowall : ∀ s ∈ (List.finRange K).flatMap (fun i => regSeg (regs i)), s ≠ Sym.wall :=
    fun s hs => (flatMap_regSeg_no_blank_wall regs _ s hs).2
  have hhome := retHome_reaches P hK (.fromProg z) _ (pos - 1) tape
    (by simpa [encodeRegsList] using hm) hnowall
  simpa [targetToMState] using hseek.trans (hstep.trans hhome)

/-- `decj` when `regs r = v + 1` decrements register `r` and jumps to `p`. -/
lemma dec_pos_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (r : Fin K) (z p : Fin P.numInstr) (v : ℕ) (regs : Fin K → ℕ) (hv : regs r = v + 1)
    (tape : ℤ → Bool) (hm : TapeMatches tape (listToCells (encodeRegsList regs))) :
    ∃ tape' : ℤ → Bool,
      TapeMatches tape' (listToCells (encodeRegsList (Function.update regs r v))) ∧
      BinReaches (compileBinTM P hK)
        (.symRead0 (.decSeek z p r), phys0 1, tape)
        (.symRead0 (.exec p), phys0 0, tape') := by
  set vals : List ℕ := ((List.finRange K).take r.1).map regs
  have hvals_len : vals.length = r.1 := by
    simp [vals, List.length_take, List.length_finRange]
  have hvals_flat : vals.flatMap regSeg = prefixSyms regs r := by
    dsimp [vals, prefixSyms]
    rw [List.flatMap_map]
  set preFull := [Sym.wall] ++ prefixSyms regs r
  set mid := regSeg v ++ suffixSyms regs r
  have hsplit : encodeRegsList regs = preFull ++ (Sym.one :: mid) := by
    rw [encodeRegsList_split regs r, hv]
    simp [preFull, mid, regSeg, List.replicate_succ, List.append_assoc]
  have hsplit1 : encodeRegsList regs = [Sym.wall] ++ vals.flatMap regSeg ++ (Sym.one :: mid) := by
    rw [hsplit, hvals_flat]
  have hseek := decSeek_segs P hK z p [Sym.wall] (Sym.one :: mid) vals (by rw [hvals_len]; exact r.2)
    tape (by rw [← hsplit1]; exact hm)
  have hfin : (⟨vals.length, by rw [hvals_len]; exact r.2⟩ : Fin K) = r := Fin.ext hvals_len
  rw [hfin] at hseek
  simp only [List.length_singleton, hvals_flat] at hseek
  have hlenPre : preFull.length = 1 + (prefixSyms regs r).length := by simp [preFull]; omega
  have hlt : preFull.length < (preFull ++ (Sym.one :: mid)).length := by simp
  have hcell : listToCells (preFull ++ (Sym.one :: mid)) preFull.length = Sym.one := by
    rw [listToCells_lt hlt]; simp
  have hstep := symStep_reaches P hK (.decSeek z p ⟨0, by omega⟩) preFull.length tape
    (listToCells (preFull ++ (Sym.one :: mid))) (by rw [← hsplit]; exact hm)
    (by rw [hcell]; simp [symTrans])
  rw [hcell] at hstep
  simp only [symTrans, ↓reduceIte, targetToMState, nextLogPos] at hstep
  set tape1 := tapeWriteSym tape preFull.length Sym.blank
  have hstep' : BinReaches (compileBinTM P hK)
      (.symRead0 (.decSeek z p ⟨0, by omega⟩), phys0 (1 + (prefixSyms regs r).length), tape)
      (.symRead0 (.decScanEnd p), phys0 (1 + (prefixSyms regs r).length + 1), tape1) := by
    simpa [hlenPre, tape1] using hstep
  have hset : (preFull ++ (Sym.one :: mid)).set preFull.length Sym.blank =
      (preFull ++ [Sym.blank]) ++ mid := by
    simp [List.set_append_right]
  have hm1 : TapeMatches tape1 (listToCells ((preFull ++ [Sym.blank]) ++ mid)) := by
    rw [← hset, ← listToCells_update_eq hlt Sym.blank]
    exact tapeMatches_writeSym (by rw [← hsplit]; exact hm) preFull.length Sym.blank
  have hmid_noblank : ∀ s ∈ mid, s ≠ Sym.blank := by
    intro s hs
    simp only [mid, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact (regSeg_no_blank_wall v s h1).1
    · exact (flatMap_regSeg_no_blank_wall regs _ s h2).1
  have hscan := decScanEnd_reaches P hK p (preFull ++ [Sym.blank]) mid tape1 hm1 hmid_noblank (by simp)
  have hlen1 : (preFull ++ [Sym.blank]).length = 1 + (prefixSyms regs r).length + 1 := by
    simp [preFull]; omega
  have hidxEnd : (preFull ++ [Sym.blank]).length + mid.length - 1 = preFull.length + mid.length := by
    simp
  rw [hlen1] at hscan
  have hscan' : BinReaches (compileBinTM P hK)
      (.symRead0 (.decScanEnd p), phys0 (1 + (prefixSyms regs r).length + 1), tape1)
      (.symRead0 (.decShift p .blank), phys0 (preFull.length + mid.length), tape1) := by
    simpa [hidxEnd, hlenPre] using hscan
  obtain ⟨tape', hm', hshift⟩ :=
    decShift_reaches P hK p preFull mid [] Sym.blank tape1
      (by simpa [List.append_assoc] using hm1) hmid_noblank (by simp [preFull])
  have hdrop : listToCells (preFull ++ mid ++ [Sym.blank] ++ []) =
      listToCells (encodeRegsList (Function.update regs r v)) := by
    have hupd : preFull ++ mid = encodeRegsList (Function.update regs r v) := by
      rw [encodeRegsList_update]
      simp [preFull, mid, List.append_assoc]
    rw [← hupd, List.append_nil]
    funext k
    have hlen_app : (preFull ++ mid ++ [Sym.blank]).length = (preFull ++ mid).length + 1 := by
      simp [List.length_append]; omega
    by_cases hk : k < (preFull ++ mid).length
    · have hk' : k < (preFull ++ mid ++ [Sym.blank]).length := by omega
      rw [listToCells_lt hk', listToCells_lt hk, List.getElem_append_left hk]
    · have hge : (preFull ++ mid).length ≤ k := Nat.le_of_not_lt hk
      rw [listToCells_ge hge]
      by_cases heq : k = (preFull ++ mid).length
      · subst heq
        rw [listToCells_lt (by simp)]
        simp
      · rw [listToCells_ge (by omega)]
  rw [hdrop] at hm'
  have hnowall : ∀ s ∈ (List.finRange K).flatMap (fun i => regSeg (Function.update regs r v i)),
      s ≠ Sym.wall :=
    fun s hs => (flatMap_regSeg_no_blank_wall _ _ s hs).2
  have hhome := retHome_reaches P hK (.fromProg p) _ (preFull.length - 1) tape'
    (by simpa [encodeRegsList] using hm') hnowall
  refine ⟨tape', hm', ?_⟩
  simpa [targetToMState] using hseek.trans (hstep'.trans (hscan'.trans (hshift.trans hhome)))

/-! ### 8. Execution of `RegHalts` and Positive-Tape Unary Input Loader -/

lemma regHalts_sim {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    {pc : Fin P.numInstr} {regs : Fin K → ℕ} {out : Bool}
    (h : RegHalts P pc regs out) :
    ∀ tape : ℤ → Bool,
      TapeMatches tape (listToCells (encodeRegsList regs)) →
      ∃ tape' : ℤ → Bool, ∃ head' : ℤ,
        BinReaches (compileBinTM P hK) (.symRead0 (.exec pc), phys0 0, tape) (.halt, head', tape') ∧
        tape' 0 = out := by
  induction h with
  | @halt pc regs out hcode =>
    intro tape hm
    have hstep := symStep_reaches_keep P hK (.exec pc) 0 tape
      (listToCells (encodeRegsList regs)) hm
      (by simp [symTrans, hcode]) (by simp [symTrans, hcode])
    simp only [symTrans, hcode, targetToMState, nextLogPos] at hstep
    set M := compileBinTM P hK
    have hm1 : binStep M (.haltMove1 out, phys0 0, tape) = (.haltMove2 out, -1, tape) := by
      have hp : phys0 0 + 1 = -1 := by unfold phys0; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hp]
      congr 2
      funext p; by_cases hpe : p = phys0 0 <;> simp [hpe]
    have hm2 : binStep M (.haltMove2 out, -1, tape) = (.haltWrite out, 0, tape) := by
      have hp : (-1 : ℤ) + 1 = 0 := by omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hp]
      congr 2
      funext p; by_cases hpe : p = -1 <;> simp [hpe]
    set tapeOut : ℤ → Bool := fun p => if p = 0 then out else tape p
    have hm3 : binStep M (.haltWrite out, 0, tape) = (.halt, 1, tapeOut) := by
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, tapeOut]
      rfl
    refine ⟨tapeOut, 1,
      hstep.trans (BinReaches.step_trans hm1 (BinReaches.step_trans hm2 (BinReaches.step hm3))),
      by simp [tapeOut]⟩
  | @inc pc r next regs out hcode hrest ih =>
    intro tape hm
    have hstep := symStep_reaches_keep P hK (.exec pc) 0 tape
      (listToCells (encodeRegsList regs)) hm
      (by simp [symTrans, hcode]) (by simp [symTrans, hcode])
    simp only [symTrans, hcode, targetToMState, nextLogPos] at hstep
    obtain ⟨tape1, _, hm1, hinc⟩ := inc_subroutine_reaches P hK (.fromProg next) r regs tape hm
    simp only [targetToMState] at hinc
    obtain ⟨tape', h', hreach, h0⟩ := ih tape1 hm1
    exact ⟨tape', h', hstep.trans (hinc.trans hreach), h0⟩
  | @decZero pc r z p regs out hcode h0 hrest ih =>
    intro tape hm
    have hstep := symStep_reaches_keep P hK (.exec pc) 0 tape
      (listToCells (encodeRegsList regs)) hm
      (by simp [symTrans, hcode]) (by simp [symTrans, hcode])
    simp only [symTrans, hcode, targetToMState, nextLogPos] at hstep
    have hdec := dec_zero_reaches P hK r z p regs h0 tape hm
    obtain ⟨tape', h', hreach, h0'⟩ := ih tape hm
    exact ⟨tape', h', hstep.trans (hdec.trans hreach), h0'⟩
  | @decPos pc r z p v regs out hcode hv hrest ih =>
    intro tape hm
    have hstep := symStep_reaches_keep P hK (.exec pc) 0 tape
      (listToCells (encodeRegsList regs)) hm
      (by simp [symTrans, hcode]) (by simp [symTrans, hcode])
    simp only [symTrans, hcode, targetToMState, nextLogPos] at hstep
    obtain ⟨tape1, hm1, hdec⟩ := dec_pos_reaches P hK r z p v regs hv tape hm
    obtain ⟨tape', h', hreach, h0'⟩ := ih tape1 hm1
    exact ⟨tape', h', hstep.trans (hdec.trans hreach), h0'⟩

/-! ### 9. Positive-Tape Unary Input Loader and Final Compiler Theorem -/

/-- `loadWalkLeft i` scans left across `[0, pos)` (all `true`), stops at `-1` (`false`), and steps to `-2`. -/
lemma loadWalkLeft_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (i : Fin 7) (pos : ℕ) (tape : ℤ → Bool)
    (hneg1 : tape (-1) = false)
    (hones : ∀ k : ℕ, k < pos → tape (k : ℤ) = true) :
    BinReaches (compileBinTM P hK)
      (.loadWalkLeft i, (pos : ℤ) - 1, tape)
      (.symRead0 (.incStart (.fromLoad i) ⟨i.1, by omega⟩), phys0 0, tape) := by
  induction pos with
  | zero =>
    set M := compileBinTM P hK
    have hstep : binStep M (.loadWalkLeft i, -1, tape) =
        (.symRead0 (.incStart (.fromLoad i) ⟨i.1, by omega⟩), phys0 0, tape) := by
      have hp : (-1 : ℤ) - 1 = phys0 0 := by unfold phys0; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hneg1, Bool.false_eq_true, hp]
      congr 2
      funext p; by_cases hpe : p = -1
      · subst hpe; simp [hneg1]
      · simp [hpe]
    exact BinReaches.step (by simpa using hstep)
  | succ pos ih =>
    set M := compileBinTM P hK
    have ht : tape (pos : ℤ) = true := hones pos (Nat.lt_succ_self pos)
    have hstep : binStep M (.loadWalkLeft i, ((pos + 1 : ℕ) : ℤ) - 1, tape) =
        (.loadWalkLeft i, (pos : ℤ) - 1, tape) := by
      have hp1 : ((pos + 1 : ℕ) : ℤ) - 1 = (pos : ℤ) := by omega
      rw [hp1]
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, ht, Bool.false_eq_true]
      congr 2
      funext p; by_cases hpe : p = (pos : ℤ)
      · subst hpe; simp [ht]
      · simp [hpe]
    exact BinReaches.step_trans hstep (ih (fun k hk => hones k (Nat.lt_succ_of_lt hk)))

/-- `loadDoneWalkLeft` scans left across `[0, pos)` (all `true`), stops at `-1`, and enters `.exec 0`. -/
lemma loadDoneWalkLeft_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (pos : ℕ) (tape : ℤ → Bool)
    (hneg1 : tape (-1) = false)
    (hones : ∀ k : ℕ, k < pos → tape (k : ℤ) = true) :
    BinReaches (compileBinTM P hK)
      (.loadDoneWalkLeft, (pos : ℤ) - 1, tape)
      (.symRead0 (.exec ⟨0, P.hpos⟩), phys0 0, tape) := by
  induction pos with
  | zero =>
    set M := compileBinTM P hK
    have hstep : binStep M (.loadDoneWalkLeft, -1, tape) =
        (.symRead0 (.exec ⟨0, P.hpos⟩), phys0 0, tape) := by
      have hp : (-1 : ℤ) - 1 = phys0 0 := by unfold phys0; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hneg1, Bool.false_eq_true, hp]
      congr 2
      funext p; by_cases hpe : p = -1
      · subst hpe; simp [hneg1]
      · simp [hpe]
    exact BinReaches.step (by simpa using hstep)
  | succ pos ih =>
    set M := compileBinTM P hK
    have ht : tape (pos : ℤ) = true := hones pos (Nat.lt_succ_self pos)
    have hstep : binStep M (.loadDoneWalkLeft, ((pos + 1 : ℕ) : ℤ) - 1, tape) =
        (.loadDoneWalkLeft, (pos : ℤ) - 1, tape) := by
      have hp1 : ((pos + 1 : ℕ) : ℤ) - 1 = (pos : ℤ) := by omega
      rw [hp1]
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, ht, Bool.false_eq_true]
      congr 2
      funext p; by_cases hpe : p = (pos : ℤ)
      · subst hpe; simp [ht]
      · simp [hpe]
    exact BinReaches.step_trans hstep (ih (fun k hk => hones k (Nat.lt_succ_of_lt hk)))

/-- `loadScanRight i` walks right across `[cur, pos)` (all `true`), overwrites the cursor `false` at `pos`
with `true`, and moves to `pos + 1` in `loadRead i`. -/
lemma loadScanRight_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (i : Fin 7) (cur pos : ℕ) (hle : cur ≤ pos) (tape : ℤ → Bool)
    (hones : ∀ k : ℕ, cur ≤ k → k < pos → tape (k : ℤ) = true)
    (hcur : tape (pos : ℤ) = false) :
    BinReaches (compileBinTM P hK)
      (.loadScanRight i, (cur : ℤ), tape)
      (.loadRead i, ((pos + 1 : ℕ) : ℤ), fun p => if p = (pos : ℤ) then true else tape p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing cur with
  | zero =>
    set M := compileBinTM P hK
    simp only [Nat.add_zero] at hcur ⊢
    have hstep : binStep M (.loadScanRight i, (cur : ℤ), tape) =
        (.loadRead i, ((cur + 1 : ℕ) : ℤ), fun p => if p = (cur : ℤ) then true else tape p) := by
      have hp : (cur : ℤ) + 1 = ((cur + 1 : ℕ) : ℤ) := by omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hcur, Bool.false_eq_true, hp]
    exact BinReaches.step hstep
  | succ d ih =>
    set M := compileBinTM P hK
    have ht : tape (cur : ℤ) = true := hones cur le_rfl (by omega)
    have hstep : binStep M (.loadScanRight i, (cur : ℤ), tape) =
        (.loadScanRight i, ((cur + 1 : ℕ) : ℤ), tape) := by
      have hp : (cur : ℤ) + 1 = ((cur + 1 : ℕ) : ℤ) := by omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, ht, hp]
      congr 2
      funext p; by_cases hpe : p = (cur : ℤ)
      · subst hpe; simp [ht]
      · simp [hpe]
    have hidx : cur + (d + 1) = (cur + 1) + d := by omega
    have hih := ih (cur + 1) (by omega)
      (fun k hk1 hk2 => hones k (by omega) (by omega))
      (by rwa [hidx] at hcur)
    rw [hidx]
    exact BinReaches.step_trans hstep hih

/-- Consumes `v` consecutive `true`s at `[pos, pos + v)`, incrementing register `i` `v` times,
leaving `[0, pos + v)` all `true` and the rest of the positive tape untouched. -/
lemma loadOnes_reaches {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (i : Fin 7) (v pos : ℕ) (regs : Fin K → ℕ) (tape : ℤ → Bool)
    (hm : TapeMatches tape (listToCells (encodeRegsList regs)))
    (hneg1 : tape (-1) = false)
    (hpref : ∀ k : ℕ, k < pos → tape (k : ℤ) = true)
    (hseg : ∀ k : ℕ, k < v → tape ((pos + k : ℕ) : ℤ) = true) :
    ∃ tape' : ℤ → Bool,
      (∀ p : ℤ, ((pos + v : ℕ) : ℤ) ≤ p → tape' p = tape p) ∧
      tape' (-1) = false ∧
      (∀ k : ℕ, k < pos + v → tape' (k : ℤ) = true) ∧
      TapeMatches tape' (listToCells (encodeRegsList (Function.update regs ⟨i.1, by omega⟩
        (regs ⟨i.1, by omega⟩ + v)))) ∧
      BinReaches (compileBinTM P hK)
        (.loadRead i, (pos : ℤ), tape)
        (.loadRead i, ((pos + v : ℕ) : ℤ), tape') := by
  induction v generalizing pos regs tape with
  | zero =>
    refine ⟨tape, fun _ _ => rfl, hneg1, by simpa using hpref, ?_, ?_⟩
    · simpa [Function.update_eq_self] using hm
    · simpa using BinReaches.refl (compileBinTM P hK) _
  | succ v ih =>
    set M := compileBinTM P hK
    have ht0 : tape (pos : ℤ) = true := by simpa using hseg 0 (Nat.zero_lt_succ v)
    set tape1 : ℤ → Bool := fun p => if p = (pos : ℤ) then false else tape p
    have h1 : binStep M (.loadRead i, (pos : ℤ), tape) =
        (.loadWalkLeft i, (pos : ℤ) - 1, tape1) := by
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, ht0, Bool.false_eq_true, tape1]
    have hneg1_1 : tape1 (-1) = false := by
      have : (-1 : ℤ) ≠ (pos : ℤ) := by omega
      simp [tape1, this, hneg1]
    have hpref_1 : ∀ k : ℕ, k < pos → tape1 (k : ℤ) = true := by
      intro k hk
      have : (k : ℤ) ≠ (pos : ℤ) := by omega
      simp [tape1, this, hpref k hk]
    have hm_1 : TapeMatches tape1 (listToCells (encodeRegsList regs)) := by
      intro j
      have h0 : phys0 j ≠ (pos : ℤ) := by unfold phys0; omega
      have h1' : phys1 j ≠ (pos : ℤ) := by unfold phys1; omega
      simp [tape1, h0, h1', (hm j).1, (hm j).2]
    have hwalk := loadWalkLeft_reaches P hK i pos tape1 hneg1_1 hpref_1
    have hstart := symStep_reaches_keep P hK (.incStart (.fromLoad i) ⟨i.1, by omega⟩) 0 tape1
      (listToCells (encodeRegsList regs)) hm_1 (by simp [symTrans]) (by simp [symTrans])
    simp only [symTrans, targetToMState, nextLogPos] at hstart
    obtain ⟨tape2, hge2, hm2, hinc⟩ :=
      inc_subroutine_reaches P hK (.fromLoad i) ⟨i.1, by omega⟩ regs tape1 hm_1
    simp only [targetToMState] at hinc
    have hb1 : binStep M (.loadBack1 i, phys0 0, tape2) = (.loadBack2 i, -1, tape2) := by
      have hp : phys0 0 + 1 = -1 := by unfold phys0; omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hp]
      congr 2; funext p; by_cases hpe : p = phys0 0 <;> simp [hpe]
    have hb2 : binStep M (.loadBack2 i, -1, tape2) = (.loadScanRight i, 0, tape2) := by
      have hp : (-1 : ℤ) + 1 = 0 := by omega
      simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hp]
      congr 2; funext p; by_cases hpe : p = -1 <;> simp [hpe]
    have hscan := loadScanRight_reaches P hK i 0 pos (Nat.zero_le pos) tape2
      (fun k _ hk => by rw [hge2 _ (by omega)]; exact hpref_1 k hk)
      (by rw [hge2 _ (by omega)]; simp [tape1])
    set tape3 : ℤ → Bool := fun p => if p = (pos : ℤ) then true else tape2 p
    have hm3 : TapeMatches tape3 (listToCells (encodeRegsList (Function.update regs ⟨i.1, by omega⟩
        (regs ⟨i.1, by omega⟩ + 1)))) := by
      intro j
      have h0 : phys0 j ≠ (pos : ℤ) := by unfold phys0; omega
      have h1' : phys1 j ≠ (pos : ℤ) := by unfold phys1; omega
      simp [tape3, h0, h1', (hm2 j).1, (hm2 j).2]
    have hneg1_3 : tape3 (-1) = false := by
      have : (-1 : ℤ) ≠ (pos : ℤ) := by omega
      simp [tape3, this, hge2 (-1) le_rfl, hneg1_1]
    have hpref_3 : ∀ k : ℕ, k < pos + 1 → tape3 (k : ℤ) = true := by
      intro k hk
      by_cases hke : k = pos
      · subst hke; simp [tape3]
      · have hlt : k < pos := by omega
        have hne : (k : ℤ) ≠ (pos : ℤ) := by omega
        have hgk : (-1 : ℤ) ≤ (k : ℤ) := by omega
        simp [tape3, hne, hge2 (k : ℤ) hgk, hpref_1 k hlt]
    have hseg_3 : ∀ k : ℕ, k < v → tape3 (((pos + 1) + k : ℕ) : ℤ) = true := by
      intro k hk
      have hne : (((pos + 1) + k : ℕ) : ℤ) ≠ (pos : ℤ) := by omega
      have hge : (-1 : ℤ) ≤ (((pos + 1) + k : ℕ) : ℤ) := by omega
      simp only [tape3, hne, ↓reduceIte, hge2 _ hge, tape1]
      have hidx : (pos + 1) + k = pos + (k + 1) := by omega
      rw [hidx]
      exact hseg (k + 1) (Nat.succ_lt_succ hk)
    obtain ⟨tape', hge', hneg1', hpref', hm', hrest⟩ :=
      ih (pos + 1) (Function.update regs ⟨i.1, by omega⟩ (regs ⟨i.1, by omega⟩ + 1)) tape3
        hm3 hneg1_3 hpref_3 hseg_3
    have hupd : Function.update (Function.update regs ⟨i.1, by omega⟩ (regs ⟨i.1, by omega⟩ + 1))
        ⟨i.1, by omega⟩ (Function.update regs ⟨i.1, by omega⟩ (regs ⟨i.1, by omega⟩ + 1)
          ⟨i.1, by omega⟩ + v) =
        Function.update regs ⟨i.1, by omega⟩ (regs ⟨i.1, by omega⟩ + (v + 1)) := by
      rw [Function.update_self, Function.update_idem]
      congr 1; omega
    have hidx' : pos + 1 + v = pos + (v + 1) := by omega
    rw [hupd] at hm'
    rw [hidx'] at hge' hpref' hrest
    refine ⟨tape', fun p hp => ?_, hneg1', hpref', hm',
      (BinReaches.step_trans h1 (hwalk.trans (hstart.trans (hinc.trans
        (BinReaches.step_trans hb1 (BinReaches.step_trans hb2 hscan)))))).trans hrest⟩
    rw [hge' p hp]
    have hne : p ≠ (pos : ℤ) := by omega
    have hge1 : (-1 : ℤ) ≤ p := by omega
    simp [tape3, hne, hge2 p hge1, tape1]

/-- Loads one full unary block `encNat v = 1^v ++ [false]` into register `i` (for `i < 6`). -/
lemma loadBlock_step {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (i : Fin 7) (hi : i.1 < 6) (v pos : ℕ) (regs : Fin K → ℕ) (hreg0 : regs ⟨i.1, by omega⟩ = 0)
    (tape : ℤ → Bool) (hm : TapeMatches tape (listToCells (encodeRegsList regs)))
    (hneg1 : tape (-1) = false)
    (hpref : ∀ k : ℕ, k < pos → tape (k : ℤ) = true)
    (hones : ∀ k : ℕ, k < v → tape ((pos + k : ℕ) : ℤ) = true)
    (hzero : tape ((pos + v : ℕ) : ℤ) = false) :
    ∃ tape' : ℤ → Bool,
      (∀ p : ℤ, ((pos + v + 1 : ℕ) : ℤ) ≤ p → tape' p = tape p) ∧
      tape' (-1) = false ∧
      (∀ k : ℕ, k < pos + v + 1 → tape' (k : ℤ) = true) ∧
      TapeMatches tape' (listToCells (encodeRegsList (Function.update regs ⟨i.1, by omega⟩ v))) ∧
      BinReaches (compileBinTM P hK)
        (.loadRead i, (pos : ℤ), tape)
        (.loadRead ⟨i.1 + 1, by omega⟩, ((pos + v + 1 : ℕ) : ℤ), tape') := by
  obtain ⟨tape1, hge1, hneg1_1, hpref1, hm1, h1⟩ :=
    loadOnes_reaches P hK i v pos regs tape hm hneg1 hpref hones
  rw [hreg0, Nat.zero_add] at hm1
  set M := compileBinTM P hK
  have hz1 : tape1 ((pos + v : ℕ) : ℤ) = false := by rw [hge1 _ le_rfl, hzero]
  set tape2 : ℤ → Bool := fun p => if p = ((pos + v : ℕ) : ℤ) then true else tape1 p
  have h2 : binStep M (.loadRead i, ((pos + v : ℕ) : ℤ), tape1) =
      (.loadRead ⟨i.1 + 1, by omega⟩, ((pos + v + 1 : ℕ) : ℤ), tape2) := by
    have hp : ((pos + v : ℕ) : ℤ) + 1 = ((pos + v + 1 : ℕ) : ℤ) := by omega
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hz1, Bool.false_eq_true, hi,
      ↓reduceDIte, hp, tape2]
  refine ⟨tape2, fun p hp => ?_, ?_, ?_, ?_, h1.trans (BinReaches.step h2)⟩
  · have hne : p ≠ ((pos + v : ℕ) : ℤ) := by omega
    simp only [tape2, hne, ↓reduceIte]
    exact hge1 p (by omega)
  · have hne : (-1 : ℤ) ≠ ((pos + v : ℕ) : ℤ) := by omega
    simp only [tape2, hne, ↓reduceIte, hneg1_1]
  · intro k hk
    by_cases hke : k = pos + v
    · subst hke; simp only [tape2, ↓reduceIte]
    · have hne : (k : ℤ) ≠ ((pos + v : ℕ) : ℤ) := by omega
      simp only [tape2, hne, ↓reduceIte]
      exact hpref1 k (by omega)
  · intro j
    have h0 : phys0 j ≠ ((pos + v : ℕ) : ℤ) := by unfold phys0; omega
    have h1' : phys1 j ≠ ((pos + v : ℕ) : ℤ) := by unfold phys1; omega
    simp only [tape2, h0, h1', ↓reduceIte, (hm1 j).1, (hm1 j).2, and_self]

/-- Loads the 7th unary block (`i = 6`) and walks left to `.exec 0` at `phys0 0`. -/
lemma loadBlock_last {K : ℕ} (P : RegProg K) (hK : 7 ≤ K)
    (v pos : ℕ) (regs : Fin K → ℕ) (hreg0 : regs ⟨6, by omega⟩ = 0)
    (tape : ℤ → Bool) (hm : TapeMatches tape (listToCells (encodeRegsList regs)))
    (hneg1 : tape (-1) = false)
    (hpref : ∀ k : ℕ, k < pos → tape (k : ℤ) = true)
    (hones : ∀ k : ℕ, k < v → tape ((pos + k : ℕ) : ℤ) = true)
    (hzero : tape ((pos + v : ℕ) : ℤ) = false) :
    ∃ tape' : ℤ → Bool,
      TapeMatches tape' (listToCells (encodeRegsList (Function.update regs ⟨6, by omega⟩ v))) ∧
      BinReaches (compileBinTM P hK)
        (.loadRead ⟨6, by decide⟩, (pos : ℤ), tape)
        (.symRead0 (.exec ⟨0, P.hpos⟩), phys0 0, tape') := by
  obtain ⟨tape1, hge1, hneg1_1, hpref1, hm1, h1⟩ :=
    loadOnes_reaches P hK ⟨6, by decide⟩ v pos regs tape hm hneg1 hpref hones
  rw [hreg0, Nat.zero_add] at hm1
  set M := compileBinTM P hK
  have hz1 : tape1 ((pos + v : ℕ) : ℤ) = false := by rw [hge1 _ le_rfl, hzero]
  set tape2 : ℤ → Bool := fun p => if p = ((pos + v : ℕ) : ℤ) then true else tape1 p
  have h2 : binStep M (.loadRead ⟨6, by decide⟩, ((pos + v : ℕ) : ℤ), tape1) =
      (.loadDoneWalkLeft, ((pos + v : ℕ) : ℤ) - 1, tape2) := by
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hz1, Bool.false_eq_true,
      lt_self_iff_false, ↓reduceDIte, tape2]
  have hneg1_2 : tape2 (-1) = false := by
    have hne : (-1 : ℤ) ≠ ((pos + v : ℕ) : ℤ) := by omega
    simp only [tape2, hne, ↓reduceIte, hneg1_1]
  have hpref_2 : ∀ k : ℕ, k < pos + v → tape2 (k : ℤ) = true := by
    intro k hk
    have hne : (k : ℤ) ≠ ((pos + v : ℕ) : ℤ) := by omega
    simp only [tape2, hne, ↓reduceIte, hpref1 k hk]
  have hm2 : TapeMatches tape2 (listToCells (encodeRegsList (Function.update regs ⟨6, by omega⟩ v))) := by
    intro j
    have h0 : phys0 j ≠ ((pos + v : ℕ) : ℤ) := by unfold phys0; omega
    have h1' : phys1 j ≠ ((pos + v : ℕ) : ℤ) := by unfold phys1; omega
    simp only [tape2, h0, h1', ↓reduceIte, (hm1 j).1, (hm1 j).2, and_self]
  have hwalk := loadDoneWalkLeft_reaches P hK (pos + v) tape2 hneg1_2 hpref_2
  exact ⟨tape2, hm2, h1.trans (BinReaches.step_trans h2 hwalk)⟩

lemma initTape_encNat_append (pre : List Bool) (v : ℕ) (suf : List Bool) :
    (∀ k : ℕ, k < v →
      initTape (pre ++ encNat v ++ suf) ((pre.length + k : ℕ) : ℤ) = true) ∧
    initTape (pre ++ encNat v ++ suf) ((pre.length + v : ℕ) : ℤ) = false := by
  constructor
  · intro k hk
    have h0 : (0 : ℤ) ≤ ((pre.length + k : ℕ) : ℤ) := by omega
    have hlt : pre.length + k < (pre ++ encNat v ++ suf).length := by
      simp [encNat]; omega
    simp only [initTape, h0, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    have h1 : (pre ++ encNat v ++ suf)[pre.length + k] = (pre ++ encNat v)[pre.length + k]'(by simp [encNat]; omega) :=
      List.getElem_append_left (by simp [encNat]; omega)
    rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
    have hsub : pre.length + k - pre.length = k := Nat.add_sub_cancel_left _ _
    simp only [hsub, encNat]
    rw [List.getElem_append_left (by simp; exact hk)]
    simp
  · have h0 : (0 : ℤ) ≤ ((pre.length + v : ℕ) : ℤ) := by omega
    have hlt : pre.length + v < (pre ++ encNat v ++ suf).length := by
      simp [encNat]
    simp only [initTape, h0, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    have h1 : (pre ++ encNat v ++ suf)[pre.length + v] = (pre ++ encNat v)[pre.length + v]'(by simp [encNat]) :=
      List.getElem_append_left (by simp [encNat])
    rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
    have hsub : pre.length + v - pre.length = v := Nat.add_sub_cancel_left _ _
    simp only [hsub, encNat]
    rw [List.getElem_append_right (by simp)]
    simp

/-- **Main Compiler Theorem (`RegProg K` → `TuringMachine`).**
Every `K`-register machine (`7 ≤ K`) compiles to a single-tape binary `TuringMachine`
matching `tmOutputs` on `encodeQuery pNum pDen rNum rDen tNum tDen prec`. -/
theorem regProg_to_turingMachine {K : ℕ} (P : RegProg K) (hK : 7 ≤ K) :
    ∃ T : TuringMachine,
      ∀ (pNum pDen rNum rDen tNum tDen prec : ℕ) (out : Bool),
        RegHalts P ⟨0, P.hpos⟩ (initQueryRegs K pNum pDen rNum rDen tNum tDen prec) out →
        tmOutputs T (encodeQuery pNum pDen rNum rDen tNum tDen prec) out := by
  obtain ⟨T, hT⟩ := (compileBinTM P hK).exists_turingMachine
  refine ⟨T, fun pNum pDen rNum rDen tNum tDen prec out hhalts => hT _ out ?_⟩
  set inp := encodeQuery pNum pDen rNum rDen tNum tDen prec
  set t0 := initTape inp
  set M := compileBinTM P hK
  -- Startup: move from 0 to -2, initialize negative tape to all-zero registers, return to 0
  have hs1 : binStep M (.start, 0, t0) = (.startToNeg, -1, t0) := by
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
    congr 2; funext p; by_cases hpe : p = 0 <;> simp [hpe]
  have hs2 : binStep M (.startToNeg, -1, t0) = (.symRead0 .initWall, phys0 0, t0) := by
    have hp : (-1 : ℤ) - 1 = phys0 0 := by unfold phys0; omega
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, hp]
    congr 2; funext p; by_cases hpe : p = -1 <;> simp [hpe]
  obtain ⟨t1, hge1, hm1, hinit⟩ := initTape_phase1 P hK t0 (fun p hp => by
    have : ¬ (0 : ℤ) ≤ p := by omega
    simp [t0, initTape, this])
  have hz1 : binStep M (.initToZero1, phys0 0, t1) = (.initToZero2, -1, t1) := by
    have hp : phys0 0 + 1 = -1 := by unfold phys0; omega
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hp]
    congr 2; funext p; by_cases hpe : p = phys0 0 <;> simp [hpe]
  have hz2 : binStep M (.initToZero2, -1, t1) = (.loadRead ⟨0, by decide⟩, 0, t1) := by
    have hp : (-1 : ℤ) + 1 = 0 := by omega
    simp only [binStep, M, compileBinTM, reduceCtorEq, ↓reduceIte, hp]
    congr 2; funext p; by_cases hpe : p = -1 <;> simp [hpe]
  have hneg1_1 : t1 (-1) = false := by
    rw [hge1 (-1) le_rfl]; simp [t0, initTape]
  -- Helper extracting the 7 unary blocks from `inp`
  have hblk0 := initTape_encNat_append [] pNum
    (encNat pDen ++ encNat rNum ++ encNat rDen ++ encNat tNum ++ encNat tDen ++ encNat prec)
  have hblk1 := initTape_encNat_append (encNat pNum) pDen
    (encNat rNum ++ encNat rDen ++ encNat tNum ++ encNat tDen ++ encNat prec)
  have hblk2 := initTape_encNat_append (encNat pNum ++ encNat pDen) rNum
    (encNat rDen ++ encNat tNum ++ encNat tDen ++ encNat prec)
  have hblk3 := initTape_encNat_append (encNat pNum ++ encNat pDen ++ encNat rNum) rDen
    (encNat tNum ++ encNat tDen ++ encNat prec)
  have hblk4 := initTape_encNat_append (encNat pNum ++ encNat pDen ++ encNat rNum ++ encNat rDen) tNum
    (encNat tDen ++ encNat prec)
  have hblk5 := initTape_encNat_append
    (encNat pNum ++ encNat pDen ++ encNat rNum ++ encNat rDen ++ encNat tNum) tDen (encNat prec)
  have hblk6 := initTape_encNat_append
    (encNat pNum ++ encNat pDen ++ encNat rNum ++ encNat rDen ++ encNat tNum ++ encNat tDen) prec []
  have hlen_enc : ∀ n, (encNat n).length = n + 1 := fun n => by simp [encNat]
  -- Load register 0 (pNum)
  set r0 : Fin K → ℕ := fun _ => 0
  obtain ⟨ta, hgea, hna, hpa, hma, hra⟩ :=
    loadBlock_step P hK ⟨0, by decide⟩ (by decide) pNum 0 r0 rfl t1 hm1 hneg1_1
      (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun k hk => by rw [hge1 _ (by omega)]; simpa [t0, inp, encodeQuery, List.append_assoc] using hblk0.1 k hk)
      (by rw [hge1 _ (by omega)]; simpa [t0, inp, encodeQuery, List.append_assoc] using hblk0.2)
  -- Load register 1 (pDen)
  set r1 := Function.update r0 ⟨0, by omega⟩ pNum
  set pos1 := 0 + pNum + 1
  obtain ⟨tb, hgeb, hnb, hpb, hmb, hrb⟩ :=
    loadBlock_step P hK ⟨1, by decide⟩ (by decide) pDen pos1 r1 (by simp [r1, r0]) ta hma hna hpa
      (fun k hk => by
        rw [hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos1, hlen_enc, List.append_assoc] using hblk1.1 k hk)
      (by
        rw [hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos1, hlen_enc, List.append_assoc] using hblk1.2)
  -- Load register 2 (rNum)
  set r2 := Function.update r1 ⟨1, by omega⟩ pDen
  set pos2 := pos1 + pDen + 1
  obtain ⟨tc, hgec, hnc, hpc, hmc, hrc⟩ :=
    loadBlock_step P hK ⟨2, by decide⟩ (by decide) rNum pos2 r2 (by simp [r2, r1, r0]) tb hmb hnb hpb
      (fun k hk => by
        rw [hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk2.1 k hk)
      (by
        rw [hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk2.2)
  -- Load register 3 (rDen)
  set r3 := Function.update r2 ⟨2, by omega⟩ rNum
  set pos3 := pos2 + rNum + 1
  obtain ⟨td, hged, hnd, hpd, hmd, hrd⟩ :=
    loadBlock_step P hK ⟨3, by decide⟩ (by decide) rDen pos3 r3 (by simp [r3, r2, r1, r0]) tc hmc hnc hpc
      (fun k hk => by
        rw [hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk3.1 k hk)
      (by
        rw [hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk3.2)
  -- Load register 4 (tNum)
  set r4 := Function.update r3 ⟨3, by omega⟩ rDen
  set pos4 := pos3 + rDen + 1
  obtain ⟨te, hgee, hne, hpe, hme, hre⟩ :=
    loadBlock_step P hK ⟨4, by decide⟩ (by decide) tNum pos4 r4 (by simp [r4, r3, r2, r1, r0]) td hmd hnd hpd
      (fun k hk => by
        rw [hged _ (by omega), hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos4, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk4.1 k hk)
      (by
        rw [hged _ (by omega), hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos4, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk4.2)
  -- Load register 5 (tDen)
  set r5 := Function.update r4 ⟨4, by omega⟩ tNum
  set pos5 := pos4 + tNum + 1
  obtain ⟨tf, hgef, hnf, hpf, hmf, hrf⟩ :=
    loadBlock_step P hK ⟨5, by decide⟩ (by decide) tDen pos5 r5 (by simp [r5, r4, r3, r2, r1, r0]) te hme hne hpe
      (fun k hk => by
        rw [hgee _ (by omega), hged _ (by omega), hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos5, pos4, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk5.1 k hk)
      (by
        rw [hgee _ (by omega), hged _ (by omega), hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos5, pos4, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk5.2)
  -- Load register 6 (prec) and jump to `.exec 0`
  set r6 := Function.update r5 ⟨5, by omega⟩ tDen
  set pos6 := pos5 + tDen + 1
  obtain ⟨tg, hmg, hrg⟩ :=
    loadBlock_last P hK prec pos6 r6 (by simp [r6, r5, r4, r3, r2, r1, r0]) tf hmf hnf hpf
      (fun k hk => by
        rw [hgef _ (by omega), hgee _ (by omega), hged _ (by omega), hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos6, pos5, pos4, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk6.1 k hk)
      (by
        rw [hgef _ (by omega), hgee _ (by omega), hged _ (by omega), hgec _ (by omega), hgeb _ (by omega), hgea _ (by omega), hge1 _ (by omega)]
        simpa [t0, inp, encodeQuery, pos6, pos5, pos4, pos3, pos2, pos1, hlen_enc, List.append_assoc, Nat.add_assoc] using hblk6.2)
  have hregs_eq : Function.update r6 ⟨6, by omega⟩ prec =
      initQueryRegs K pNum pDen rNum rDen tNum tDen prec := by
    funext idx
    rcases idx with ⟨n, hn⟩
    match n with
    | 0 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | 1 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | 2 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | 3 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | 4 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | 5 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | 6 => simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs]
    | m + 7 =>
      simp [r6, r5, r4, r3, r2, r1, r0, initQueryRegs, Fin.ext_iff]
  rw [hregs_eq] at hmg
  obtain ⟨tapeOut, headOut, hexec, hout⟩ := regHalts_sim P hK hhalts tg hmg
  refine ⟨tapeOut, headOut, ?_, hout⟩
  exact BinReaches.step_trans hs1 (BinReaches.step_trans hs2 (hinit.trans
    (BinReaches.step_trans hz1 (BinReaches.step_trans hz2
      (hra.trans (hrb.trans (hrc.trans (hrd.trans (hre.trans (hrf.trans (hrg.trans hexec)))))))))))

end InfoTheory.Solutions.BscFeedbackReliabilityFunctionSupport


