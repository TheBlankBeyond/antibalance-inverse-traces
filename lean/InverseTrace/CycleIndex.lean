import InverseTrace.SignedGraphs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace InverseTrace.Signing.Walk

variable {V : Type*} {S : Signing V} {u v a b : V}

/-- Order the vertices along a walk, including its terminal occurrence. -/
def index : ∀ {u v : V} (p : Walk S u v), Fin (p.length + 1) → V
  | _, _, .nil u => fun _ => u
  | _, _, @step _ _ i _ _ _ p => Fin.cases i p.index

@[simp] theorem index_zero (p : Walk S u v) : p.index 0 = u := by
  cases p <;> rfl

@[simp] theorem index_step_succ {z : V} (e : S.edge u v) (p : Walk S v z)
    (i : Fin (p.length + 1)) : (step e p).index i.succ = p.index i := by
  exact Fin.cases_succ (motive := fun _ => V) (zero := u) (succ := p.index) i

@[simp] theorem index_last (p : Walk S u v) : p.index (Fin.last p.length) = v := by
  induction p with
  | nil => rfl
  | step e p ih =>
    rw [show Fin.last (step e p).length = (Fin.last p.length).succ from Fin.ext rfl,
      index_step_succ]
    exact ih

theorem ofFn_index (p : Walk S u v) : List.ofFn p.index = p.vertices ++ [v] := by
  induction p with
  | nil => simp [index, List.ofFn_succ]
  | step e p ih =>
    rw [show List.ofFn (step e p).index = _ from List.ofFn_succ]
    simp only [index_zero, step_vertices, List.cons_append, List.cons.injEq, true_and]
    exact (congrArg List.ofFn (funext (index_step_succ e p))).trans ih

theorem mem_index_iff (p : Walk S u v) : a ∈ p.vertices ++ [v] ↔ ∃ i, p.index i = a := by
  rw [← p.ofFn_index]
  exact List.mem_ofFn

theorem index_injective (p : Walk S u v) (hp : (p.vertices ++ [v]).Nodup) :
    Function.Injective p.index := by
  rwa [← List.nodup_ofFn, p.ofFn_index]

private theorem step_index_first {z : V} (e : S.edge u v) (p : Walk S v z) :
    (step e p).index ((0 : Fin (p.length + 1)).castSucc) = u ∧
    (step e p).index ((0 : Fin (p.length + 1)).succ) = v := by
  exact ⟨index_zero _, (index_step_succ e p 0).trans (index_zero p)⟩

private theorem step_index_next {z : V} (e : S.edge u v) (p : Walk S v z) (i : Fin p.length) :
    (step e p).index i.succ.castSucc = p.index i.castSucc ∧
    (step e p).index i.succ.succ = p.index i.succ := by
  simpa only [← Fin.succ_castSucc, index_step_succ] using
    (And.intro (index_step_succ e p i.castSucc) (index_step_succ e p i.succ))

theorem edge_index_succ (p : Walk S u v) (i : Fin p.length) :
    S.edge (p.index i.castSucc) (p.index i.succ) := by
  induction p with
  | nil => exact Fin.elim0 i
  | step e p ih =>
    refine Fin.cases (motive := fun j => S.edge ((step e p).index j.castSucc)
      ((step e p).index j.succ)) ?_ (fun j => ?_) i
    · simpa only [(step_index_first e p).1, (step_index_first e p).2] using e
    · simpa only [(step_index_next e p j).1, (step_index_next e p j).2] using ih j

/-- Traversing an unoriented edge is equivalent to occupying adjacent indices. -/
theorem uses_iff_index_succ (p : Walk S u v) : p.uses a b ↔
    ∃ i : Fin p.length,
      (p.index i.castSucc = a ∧ p.index i.succ = b) ∨
      (p.index i.castSucc = b ∧ p.index i.succ = a) := by
  induction p with
  | nil => simp [uses]
  | step e p ih =>
    rw [step_uses, ih]
    constructor
    · rintro (h | h | ⟨i, h⟩)
      · exact ⟨(0 : Fin (p.length + 1)), .inl
          ⟨(step_index_first e p).1.trans h.1, (step_index_first e p).2.trans h.2⟩⟩
      · exact ⟨(0 : Fin (p.length + 1)), .inr
          ⟨(step_index_first e p).1.trans h.1, (step_index_first e p).2.trans h.2⟩⟩
      · exact ⟨i.succ, by simpa only [(step_index_next e p i).1, (step_index_next e p i).2] using h⟩
    · rintro ⟨i, h⟩
      refine Fin.cases (motive := fun i =>
        ((index (.step e p) i.castSucc = a ∧ index (.step e p) i.succ = b) ∨
         (index (.step e p) i.castSucc = b ∧ index (.step e p) i.succ = a)) → _) ?_ ?_ i h
      · intro h₀
        rcases h₀ with h | h
        · exact .inl (by simpa only [(step_index_first e p).1, (step_index_first e p).2] using h)
        · exact .inr (.inl
            (by simpa only [(step_index_first e p).1, (step_index_first e p).2] using h))
      · intro j hj
        exact .inr (.inr ⟨j,
          by simpa only [(step_index_next e p j).1, (step_index_next e p j).2] using hj⟩)

theorem uses_at_indices_iff (p : Walk S u v) (hp : Function.Injective p.index)
    (i j : Fin (p.length + 1)) : p.uses (p.index i) (p.index j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [uses_iff_index_succ]
  constructor
  · rintro ⟨k, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
    · rw [← hp hi, ← hp hj]
      exact .inl rfl
    · rw [← hp hi, ← hp hj]
      exact .inr rfl
  · rintro (h | h)
    · let k : Fin p.length := ⟨i.val, by omega⟩
      exact ⟨k, .inl ⟨by rfl, congrArg p.index (Fin.ext h)⟩⟩
    · let k : Fin p.length := ⟨j.val, by omega⟩
      exact ⟨k, .inr ⟨by rfl, congrArg p.index (Fin.ext h)⟩⟩

end InverseTrace.Signing.Walk

namespace InverseTrace.Signing

/-- The linear order after removing the edge joining the two endpoints. -/
def cyclePosition (m : ℕ) : Fin 2 ⊕ Fin (m + 1) → Fin (m + 3)
  | .inl i => if i = 0 then 0 else Fin.last (m + 2)
  | .inr i => ⟨i.val + 1, by omega⟩

theorem cyclePosition_injective (m : ℕ) : Function.Injective (cyclePosition m) := by
  intro a b h
  have hv := congrArg Fin.val h
  rcases a with a | a <;> rcases b with b | b
  · fin_cases a <;> fin_cases b <;> simp_all [cyclePosition]
  · have hb := b.isLt
    fin_cases a
    · change 0 = b.val + 1 at hv
      omega
    · change m + 2 = b.val + 1 at hv
      omega
  · have ha := a.isLt
    fin_cases b
    · change a.val + 1 = 0 at hv
      omega
    · change a.val + 1 = m + 2 at hv
      omega
  · simp only [cyclePosition] at hv
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- Adjacency along the open path in block coordinates. -/
def cyclePathEdge {m : ℕ} (i j : Fin 2 ⊕ Fin (m + 1)) : Prop :=
  (cyclePosition m i).val + 1 = (cyclePosition m j).val ∨
    (cyclePosition m j).val + 1 = (cyclePosition m i).val

/-- The edge joining the two endpoint blocks. -/
def cycleClosingEdge {m : ℕ} (i j : Fin 2 ⊕ Fin (m + 1)) : Prop :=
  (i = .inl 0 ∧ j = .inl 1) ∨ (i = .inl 1 ∧ j = .inl 0)

@[simp] theorem cyclePathEdge_endpoints {m : ℕ} (i j : Fin 2) :
    ¬ cyclePathEdge (.inl i : Fin 2 ⊕ Fin (m + 1)) (.inl j) := by
  fin_cases i <;> fin_cases j <;> simp [cyclePathEdge, cyclePosition]

theorem cyclePathEdge_endpoint_interior {m : ℕ} (i : Fin 2) (j : Fin (m + 1)) :
    cyclePathEdge (.inl i) (.inr j) ↔ j = if i = 0 then 0 else Fin.last m := by
  fin_cases i
  · change (0 + 1 = j.val + 1 ∨ j.val + 1 + 1 = 0) ↔ j = (0 : Fin (m + 1))
    rw [Fin.ext_iff, Fin.val_zero]
    omega
  · have hj := j.isLt
    change (m + 2 + 1 = j.val + 1 ∨ j.val + 1 + 1 = m + 2) ↔ j = Fin.last m
    rw [Fin.ext_iff, Fin.val_last]
    omega

theorem cyclePathEdge_symm {m : ℕ} (i j : Fin 2 ⊕ Fin (m + 1)) :
    cyclePathEdge i j ↔ cyclePathEdge j i := or_comm

@[simp] theorem cyclePathEdge_interior {m : ℕ} (i j : Fin (m + 1)) :
    cyclePathEdge (.inr i) (.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp [cyclePathEdge, cyclePosition]

theorem cyclePathEdge_not_closing {m : ℕ} {i j : Fin 2 ⊕ Fin (m + 1)}
    (h : cycleClosingEdge i j) : ¬ cyclePathEdge i j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

variable {V : Type*} {S : Signing V}

/-- An induced bad cycle, in canonical endpoint/path coordinates, together with
a switching that leaves only the closing edge positive. -/
theorem Walk.indexed_induced_bad_cycle {u : V} (p : Walk S u u)
    (hCycle : p.IsCycle) (hInduced : p.Induced) (hBad : p.odd = true) :
    ∃ (m : ℕ) (f : Fin 2 ⊕ Fin (m + 1) → V) (s : V → Bool),
      Function.Injective f ∧ p.length = m + 3 ∧
      (∀ i j, S.edge (f i) (f j) ↔ cycleClosingEdge i j ∨ cyclePathEdge i j) ∧
      (∀ i j, cycleClosingEdge i j →
        S.positive (f i) (f j) ≠ Bool.xor (s (f i)) (s (f j))) ∧
      (∀ i j, cyclePathEdge i j →
        S.positive (f i) (f j) = Bool.xor (s (f i)) (s (f j))) := by
  obtain ⟨v, h, tail, s, rfl, hs, hclose⟩ := p.canonical_switch_bad_cycle hCycle hBad
  have hnd : (tail.vertices ++ [u]).Nodup := List.nodup_append_comm.mpr hCycle.2
  have hTail := tail.index_injective hnd
  have hlen : 2 ≤ tail.length := by
    have hpos := hCycle.1
    rw [step_length] at hpos
    omega
  let m := tail.length - 2
  have hm : tail.length = m + 2 := by omega
  let g (i : Fin 2 ⊕ Fin (m + 1)) : Fin (tail.length + 1) :=
    Fin.cast (by omega) (cyclePosition m i)
  let f (i : Fin 2 ⊕ Fin (m + 1)) : V := tail.index (g i)
  have hg : Function.Injective g := by
    intro i j he
    exact cyclePosition_injective m (Fin.ext (show (g i).val = (g j).val from congrArg Fin.val he))
  have hf : Function.Injective f := hTail.comp hg
  have hleft : f (.inl 0) = v := by
    have hz : g (.inl 0) = 0 := Fin.ext rfl
    simp only [f, hz, index_zero]
  have hright : f (.inl 1) = u := by
    have hlast : g (.inl 1) = Fin.last tail.length := by
      apply Fin.ext
      simp [g, cyclePosition, hm]
    simp only [f, hlast, index_last]
  have hmem (i : Fin 2 ⊕ Fin (m + 1)) : f i ∈ (step h tail).vertices := by
    have hh := (tail.mem_index_iff (a := f i)).mpr ⟨g i, rfl⟩
    simpa [List.mem_append, or_comm] using hh
  have hstep (i j : Fin 2 ⊕ Fin (m + 1)) :
      tail.uses (f i) (f j) ↔ cyclePathEdge i j := tail.uses_at_indices_iff hTail (g i) (g j)
  have hends (i j : Fin 2 ⊕ Fin (m + 1)) :
      (u = f i ∧ v = f j) ∨ (u = f j ∧ v = f i) ↔ cycleClosingEdge i j := by
    rw [← hleft, ← hright]
    simp only [hf.eq_iff, cycleClosingEdge]
    tauto
  refine ⟨m, f, s, hf, by simp [hm], ?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro he
      have hu := hInduced (hmem i) (hmem j) he
      simpa only [step_uses, ← or_assoc, hends i j, hstep i j] using hu
    · intro he
      rcases he with hClosing | hp
      · rcases hClosing with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa only [hleft, hright] using S.edge_symm h
        · simpa only [hleft, hright] using h
      · obtain ⟨k, ⟨hk, hk'⟩ | ⟨hk, hk'⟩⟩ :=
          (tail.uses_iff_index_succ).mp ((hstep i j).mpr hp)
        · rw [← hk, ← hk']
          exact tail.edge_index_succ k
        · rw [← hk, ← hk']
          exact S.edge_symm (tail.edge_index_succ k)
  · intro i j
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa only [hleft, hright, S.positive_symm v u, Bool.xor_comm (s v) (s u)] using hclose
    · simpa only [hleft, hright] using hclose
  · intro i j he
    exact hs ((hstep i j).mpr he)

end InverseTrace.Signing
