import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Nodup
import Mathlib.Data.Quot
import Mathlib.Tactic.Tauto

namespace InverseTrace

/-- A symmetric simple signed support. The Boolean value records a positive edge. -/
structure Signing (V : Type*) where
  edge : V → V → Prop
  edge_symm : ∀ {u v}, edge u v → edge v u
  no_loop : ∀ u, ¬ edge u u
  positive : V → V → Bool
  positive_symm : ∀ u v, positive u v = positive v u

namespace Signing

variable {V : Type*} (S : Signing V)

/-- The edge is negative after switching exactly when its original positive-edge indicator
is the XOR of the two switching indicators. -/
def Antibalanced : Prop :=
  ∃ switch : V → Bool, ∀ ⦃u v⦄, S.edge u v → S.positive u v = Bool.xor (switch u) (switch v)

/-- A walk in the support. The indices record its first and last vertices. -/
inductive Walk : V → V → Type _ where
  | nil (u : V) : Walk u u
  | step {u v z : V} (h : S.edge u v) (tail : Walk v z) : Walk u z

namespace Walk

variable {S} {u v z a b : V}

def length : ∀ {u v : V}, Walk S u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .step _ w => w.length + 1

/-- Vertices of a walk, excluding its last occurrence of the terminal vertex. -/
def vertices : ∀ {u v : V}, Walk S u v → List V
  | _, _, .nil _ => []
  | _, _, @Walk.step _ _ i _ _ _ w => i :: w.vertices

/-- The parity of the number of positive edges, i.e. the sign in the negated signing. -/
def odd : ∀ {u v : V}, Walk S u v → Bool
  | _, _, .nil _ => false
  | _, _, @Walk.step _ _ i j _ _ w => Bool.xor (S.positive i j) w.odd

def append : ∀ {u v z : V}, Walk S u v → Walk S v z → Walk S u z
  | _, _, _, .nil _, q => q
  | _, _, _, .step h p, q => .step h (p.append q)

def single (h : S.edge u v) : Walk S u v := .step h (.nil v)

def reverse : ∀ {u v : V}, Walk S u v → Walk S v u
  | _, _, .nil _ => .nil _
  | _, _, .step h p => p.reverse.append (single (S.edge_symm h))

/-- Whether a walk traverses the given pair of vertices in either direction. -/
def uses : ∀ {u v : V}, Walk S u v → V → V → Prop
  | _, _, .nil _, _, _ => False
  | _, _, @Walk.step _ _ i j _ _ p, a, b =>
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ p.uses a b

@[simp] theorem nil_length : (nil (S := S) u).length = 0 := rfl
@[simp] theorem nil_vertices : (nil (S := S) u).vertices = [] := rfl
@[simp] theorem nil_odd : (nil (S := S) u).odd = false := rfl
@[simp] theorem step_length (h : S.edge u v) (p : Walk S v z) :
    (step h p).length = p.length + 1 := rfl
@[simp] theorem step_vertices (h : S.edge u v) (p : Walk S v z) :
    (step h p).vertices = u :: p.vertices := rfl
@[simp] theorem step_odd (h : S.edge u v) (p : Walk S v z) :
    (step h p).odd = Bool.xor (S.positive u v) p.odd := rfl
@[simp] theorem step_uses (h : S.edge u v) (p : Walk S v z) :
    (step h p).uses a b ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ p.uses a b := Iff.rfl

@[simp] theorem single_length (h : S.edge u v) : (single h).length = 1 := rfl
@[simp] theorem single_odd (h : S.edge u v) : (single h).odd = S.positive u v := by
  simp [single]

@[simp] theorem length_append (p : Walk S u v) (q : Walk S v z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | step h p ih =>
    simp only [append, step_length, ih]
    omega

@[simp] theorem odd_append (p : Walk S u v) (q : Walk S v z) :
    (p.append q).odd = Bool.xor p.odd q.odd := by
  induction p with
  | nil => simp [append]
  | step h p ih => simp [append, ih]

@[simp] theorem uses_append (p : Walk S u v) (q : Walk S v z) :
    (p.append q).uses a b ↔ p.uses a b ∨ q.uses a b := by
  induction p with
  | nil => simp [append, uses]
  | step h p ih => simp [append, ih, or_assoc]

@[simp] theorem odd_reverse (p : Walk S u v) : p.reverse.odd = p.odd := by
  induction p with
  | nil => rfl
  | step h p ih => simp [reverse, ih, S.positive_symm, Bool.xor_comm]

theorem uses_symm (p : Walk S u v) : p.uses a b ↔ p.uses b a := by
  induction p with
  | nil => rfl
  | step h p ih => simp only [step_uses, ih]; tauto

theorem source_mem_vertices_end (p : Walk S u v) : u ∈ p.vertices ++ [v] := by
  cases p <;> simp

theorem mem_vertices_end_of_uses (p : Walk S u v) (h : p.uses a b) :
    a ∈ p.vertices ++ [v] ∧ b ∈ p.vertices ++ [v] := by
  induction p with
  | nil => exact False.elim h
  | @step i j k hij tail ih =>
    rw [step_uses] at h
    have hj := tail.source_mem_vertices_end
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ht
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hj⟩
    · exact ⟨List.mem_cons_of_mem _ hj, List.mem_cons_self⟩
    · obtain ⟨ha, hb⟩ := ih ht
      simpa only [step_vertices, List.cons_append, List.mem_cons] using
        And.intro (Or.inr ha : a = i ∨ a ∈ tail.vertices ++ [k])
                  (Or.inr hb : b = i ∨ b ∈ tail.vertices ++ [k])

theorem odd_of_switch_on_walk (switch : V → Bool) (p : Walk S u v)
    (h : ∀ ⦃a b⦄, p.uses a b → S.positive a b = Bool.xor (switch a) (switch b)) :
    p.odd = Bool.xor (switch u) (switch v) := by
  induction p with
  | nil => simp
  | @step i j k hij p ih =>
    have hp := ih fun _ _ hu => h (by simp only [step_uses]; exact .inr (.inr hu))
    have hab := h (a := i) (b := j) (by simp)
    rw [step_odd, hp, hab]
    cases switch i <;> cases switch j <;> cases switch k <;> decide

/-- A path with no repeated vertex can be switched so all its edges are negative. -/
theorem exists_switch_on_path (p : Walk S u v) (hs : (p.vertices ++ [v]).Nodup) :
    ∃ switch : V → Bool,
      ∀ ⦃a b⦄, p.uses a b → S.positive a b = Bool.xor (switch a) (switch b) := by
  classical
  induction p with
  | nil =>
    refine ⟨fun _ => false, ?_⟩
    intro a b hu
    exact False.elim hu
  | @step i j k hij p ih =>
    have hs' : (i :: p.vertices ++ [k]).Nodup := hs
    obtain ⟨hnot, huniq⟩ := List.nodup_cons.mp hs'
    obtain ⟨s, hsign⟩ := ih huniq
    let t (a : V) := if a = i then Bool.xor (S.positive i j) (s j) else s a
    have agree (a : V) (ha : a ∈ p.vertices ++ [k]) : t a = s a := by
      have hne : a ≠ i := fun e => hnot (e ▸ ha)
      simp [t, hne]
    refine ⟨t, ?_⟩
    intro a b hu
    rw [step_uses] at hu
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hp
    · rw [agree j p.source_mem_vertices_end]
      simp only [t, if_pos rfl]
      cases S.positive i j <;> cases s j <;> decide
    · rw [S.positive_symm j i, Bool.xor_comm (t j) (t i), agree j p.source_mem_vertices_end]
      simp only [t, if_pos rfl]
      cases S.positive i j <;> cases s j <;> decide
    · obtain ⟨ha, hb⟩ := p.mem_vertices_end_of_uses hp
      simpa only [agree a ha, agree b hb] using hsign hp

theorem length_pos_of_mem {p : Walk S u v} (h : a ∈ p.vertices) : 0 < p.length := by
  cases p with
  | nil => simp at h
  | step => simp

theorem eq_of_length_eq_zero (p : Walk S u v) (h : p.length = 0) : u = v := by
  cases p with
  | nil => rfl
  | step => simp at h

theorem uses_of_length_eq_one (p : Walk S u v) (h : p.length = 1) : p.uses u v := by
  cases p with
  | nil => simp at h
  | step hEdge tail =>
    have hz : tail.length = 0 := by simp at h; exact h
    have hv := tail.eq_of_length_eq_zero hz
    subst_vars
    simp

theorem odd_of_switch (switch : V → Bool)
    (h : ∀ ⦃i j⦄, S.edge i j → S.positive i j = Bool.xor (switch i) (switch j))
    (p : Walk S u v) : p.odd = Bool.xor (switch u) (switch v) := by
  induction p with
  | nil => simp
  | @step i j k hij p ih =>
    rw [step_odd, h hij, ih]
    cases switch i <;> cases switch j <;> cases switch k <;> decide

/-- Split a walk at an occurrence preceding its terminal vertex. -/
theorem split_at_mem (p : Walk S u v) (h : a ∈ p.vertices) :
    ∃ (pre : Walk S u a) (suf : Walk S a v), p = pre.append suf ∧ 0 < suf.length := by
  induction p with
  | nil => simp at h
  | @step i j _ hij tail ih =>
    simp only [step_vertices, List.mem_cons] at h
    rcases h with h | h
    · subst a
      exact ⟨.nil i, .step hij tail, rfl, by simp⟩
    · obtain ⟨pre, suf, hp, hs⟩ := ih h
      exact ⟨.step hij pre, suf, by simp [append, hp], hs⟩

/-- Two distinct vertices can be visited in one of the two linear orders. -/
theorem split_at_pair (p : Walk S u v) (ha : a ∈ p.vertices) (hb : b ∈ p.vertices)
    (hab : a ≠ b) :
    (∃ (pre : Walk S u a) (mid : Walk S a b) (suf : Walk S b v),
      p = pre.append (mid.append suf)) ∨
    (∃ (pre : Walk S u b) (mid : Walk S b a) (suf : Walk S a v),
      p = pre.append (mid.append suf)) := by
  induction p with
  | nil => simp at ha
  | @step i j _ hij tail ih =>
    simp only [step_vertices, List.mem_cons] at ha hb
    rcases ha with ha | ha
    · subst a
      rcases hb with h | hb
      · exact (hab h.symm).elim
      · obtain ⟨pre, suf, h, _⟩ := tail.split_at_mem hb
        exact Or.inl ⟨.nil i, .step hij pre, suf, by simp [append, h]⟩
    · rcases hb with hb | hb
      · subst b
        obtain ⟨pre, suf, h, _⟩ := tail.split_at_mem ha
        exact Or.inr ⟨.nil i, .step hij pre, suf, by simp [append, h]⟩
      · rcases ih ha hb with ⟨pre, mid, suf, h⟩ | ⟨pre, mid, suf, h⟩
        · exact Or.inl ⟨.step hij pre, mid, suf, by simp [append, h]⟩
        · exact Or.inr ⟨.step hij pre, mid, suf, by simp [append, h]⟩

/-- A repeated vertex determines a positive-length closed segment and leaves a
positive-length remaining suffix. -/
theorem split_at_duplicate (p : Walk S u v) (h : ¬ p.vertices.Nodup) :
    ∃ (i : V) (pre : Walk S u i) (loop : Walk S i i) (suf : Walk S i v),
      p = pre.append (loop.append suf) ∧ 0 < loop.length ∧ 0 < suf.length := by
  classical
  induction p with
  | nil => simp at h
  | @step i j _ hij tail ih =>
    by_cases hm : i ∈ tail.vertices
    · obtain ⟨pre, suf, hp, hs⟩ := tail.split_at_mem hm
      exact ⟨i, .nil i, .step hij pre, suf, by simp [append, hp], by simp, hs⟩
    · have hn : ¬ tail.vertices.Nodup := by simpa [List.nodup_cons, hm] using h
      obtain ⟨k, pre, loop, suf, hp, hl, hs⟩ := ih hn
      exact ⟨k, .step hij pre, loop, suf, by simp [append, hp], hl, hs⟩

/-- Simple closed walks, with the repeated terminal vertex omitted in `vertices`. -/
def IsCycle (p : Walk S u u) : Prop := 3 ≤ p.length ∧ p.vertices.Nodup

/-- Every edge of the induced support on the cycle vertices is a cycle edge. -/
def Induced (p : Walk S u u) : Prop :=
  ∀ ⦃a b⦄, a ∈ p.vertices → b ∈ p.vertices → S.edge a b → p.uses a b

/-- Minimality among bad closed walks, used to prove that a minimal walk is a cycle. -/
def IsShortestBad (p : Walk S u u) : Prop :=
  p.odd = true ∧ ∀ (v : V) (q : Walk S v v), q.odd = true → p.length ≤ q.length

/-- In a simple bad cycle, one edge can be left positive and every other traversed
edge switched negative. The omitted edge closes the remaining simple path. -/
theorem canonical_switch_bad_cycle (p : Walk S u u) (hc : p.IsCycle) (ho : p.odd = true) :
    ∃ (v : V) (h : S.edge u v) (tail : Walk S v u) (switch : V → Bool),
      p = .step h tail ∧
      (∀ ⦃a b⦄, tail.uses a b → S.positive a b = Bool.xor (switch a) (switch b)) ∧
      S.positive u v ≠ Bool.xor (switch u) (switch v) := by
  cases p with
  | nil => simp at ho
  | @step _ v _ h tail =>
    have hnd : (u :: tail.vertices).Nodup := hc.2
    have key : (tail.vertices ++ [u]).Nodup := by
      exact List.nodup_append_comm.mpr hnd
    obtain ⟨switch, hs⟩ := tail.exists_switch_on_path key
    refine ⟨v, h, tail, switch, rfl, hs, ?_⟩
    intro hEq
    rw [step_odd, tail.odd_of_switch_on_walk switch hs, hEq] at ho
    simp [Bool.xor_comm (switch v) (switch u)] at ho

theorem closed_odd_length (p : Walk S u u) (h : p.odd = true) : 3 ≤ p.length := by
  cases p with
  | nil => simp at h
  | @step i j _ hij tail =>
    cases tail with
    | nil => exact (S.no_loop _ hij).elim
    | @step _ k _ hjk suffix =>
      cases suffix with
      | nil => simp [S.positive_symm u j] at h
      | step =>
        simp only [step_length]
        omega

theorem isCycle_of_isShortestBad (p : Walk S u u) (h : p.IsShortestBad) : p.IsCycle := by
  refine ⟨p.closed_odd_length h.1, ?_⟩
  by_contra hn
  obtain ⟨i, pre, loop, suf, hp, hl, hs⟩ := p.split_at_duplicate hn
  have lengths : p.length = pre.length + (loop.length + suf.length) := by
    rw [hp, length_append, length_append]
  have even_loop : loop.odd = false := by
    cases hloop : loop.odd
    · rfl
    · have contradict := h.2 i loop hloop
      omega
  let rest := pre.append suf
  have hrest : rest.odd = true := by
    have hodd := h.1
    rw [hp, odd_append, odd_append, even_loop] at hodd
    simpa [rest] using hodd
  have contradict := h.2 u rest hrest
  dsimp only [rest] at contradict
  rw [length_append] at contradict
  omega

private theorem uses_of_shortestBad_split
    (p : Walk S u u) (h : p.IsShortestBad) (hab : S.edge a b)
    (pre : Walk S u a) (mid : Walk S a b) (suf : Walk S b u)
    (hp : p = pre.append (mid.append suf)) : p.uses a b := by
  by_contra hn
  have hne : a ≠ b := fun he => S.no_loop a (he ▸ hab)
  let rest := suf.append pre
  have hlmid : 2 ≤ mid.length := by
    by_contra nh
    have hp0 : mid.length ≠ 0 := fun hzero => hne (mid.eq_of_length_eq_zero hzero)
    have hp1 : mid.length = 1 := by omega
    have hm := mid.uses_of_length_eq_one hp1
    rw [hp, uses_append, uses_append] at hn
    exact hn (.inr (.inl hm))
  have hlrest : 2 ≤ rest.length := by
    by_contra nh
    have hp0 : rest.length ≠ 0 := fun hzero => hne (rest.eq_of_length_eq_zero hzero).symm
    have hp1 : rest.length = 1 := by omega
    have hm := (rest.uses_symm (a := b) (b := a)).mp (rest.uses_of_length_eq_one hp1)
    dsimp only [rest] at hm
    rw [uses_append] at hm
    rw [hp, uses_append, uses_append] at hn
    rcases hm with hm | hm
    · exact hn (.inr (.inr hm))
    · exact hn (.inl hm)
  let c₁ := mid.append (single (S.edge_symm hab))
  let c₂ := rest.append (single hab)
  have lengths : p.length = mid.length + rest.length := by
    rw [hp]
    simp [rest]
    omega
  have hc₁ : c₁.length < p.length := by
    simp only [c₁, length_append, single_length]
    omega
  have hc₂ : c₂.length < p.length := by
    simp only [c₂, length_append, single_length]
    omega
  have heven (i : V) (q : Walk S i i) (hq : q.length < p.length) : q.odd = false := by
    cases hqodd : q.odd
    · rfl
    · exact (Nat.not_le.mpr hq (h.2 i q hqodd)).elim
  have h₁ := heven a c₁ hc₁
  have h₂ := heven b c₂ hc₂
  have hodd := h.1
  rw [hp, odd_append, odd_append] at hodd
  simp only [c₁, odd_append, single_odd, S.positive_symm b a] at h₁
  simp only [c₂, rest, odd_append, single_odd] at h₂
  cases hp₀ : pre.odd <;> cases hm₀ : mid.odd <;> cases hs₀ : suf.odd <;>
    cases hab₀ : S.positive a b <;>
    simp_all

/-- The shortest bad closed walk is induced. Both proper cycles cut by a putative
chord are shorter, and the chord contributes twice to the total parity. -/
theorem induced_of_isShortestBad (p : Walk S u u) (h : p.IsShortestBad) : p.Induced := by
  intro a b ha hb he
  have hne : a ≠ b := fun heq => S.no_loop a (heq ▸ he)
  rcases p.split_at_pair ha hb hne with ⟨pre, mid, suf, hp⟩ | ⟨pre, mid, suf, hp⟩
  · exact p.uses_of_shortestBad_split h he pre mid suf hp
  · exact (p.uses_symm (a := b) (b := a)).mp
      (p.uses_of_shortestBad_split h (S.edge_symm he) pre mid suf hp)

theorem exists_shortestBad (h : ∃ (u : V) (p : Walk S u u), p.odd = true) :
    ∃ (u : V) (p : Walk S u u), p.IsShortestBad := by
  classical
  have hn : ∃ n, ∃ (u : V) (p : Walk S u u), p.odd = true ∧ p.length = n := by
    obtain ⟨u, p, hp⟩ := h
    exact ⟨p.length, u, p, hp, rfl⟩
  obtain ⟨u, p, hp, hlen⟩ := Nat.find_spec hn
  refine ⟨u, p, hp, ?_⟩
  intro v q hq
  rw [hlen]
  exact Nat.find_min' hn ⟨v, q, hq, rfl⟩

private theorem odd_cast_source {u' : V} (h : u = u') (p : Walk S u v) :
    (h ▸ p : Walk S u' v).odd = p.odd := by
  subst u'
  rfl

end Walk

/-- Reachability in the unsigned support. -/
def reachability : Setoid V where
  r u v := Nonempty (Walk S u v)
  iseqv :=
    ⟨fun u => ⟨Walk.nil u⟩,
     fun ⟨p⟩ => ⟨p.reverse⟩,
     fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩

/-- Sign potentials are path parities relative to an arbitrary representative of
each connected component. -/
theorem antibalanced_iff_closed_even :
    S.Antibalanced ↔ ∀ (u : V) (p : Walk S u u), p.odd = false := by
  constructor
  · rintro ⟨switch, hswitch⟩ u p
    simpa using p.odd_of_switch switch hswitch
  · intro h
    classical
    let component (u : V) : Quotient S.reachability := Quotient.mk S.reachability u
    let root (u : V) : V := (component u).out
    have reachable (u : V) : Nonempty (Walk S (root u) u) :=
      Quotient.exact (Quotient.out_eq (component u))
    let path (u : V) : Walk S (root u) u := Classical.choice (reachable u)
    refine ⟨fun u => (path u).odd, ?_⟩
    intro u v huv
    have hc : component v = component u := Quotient.sound ⟨Walk.single (S.edge_symm huv)⟩
    have hr : root v = root u := congrArg Quotient.out hc
    let q : Walk S (root u) v := hr ▸ path v
    have hq : q.odd = (path v).odd := Walk.odd_cast_source hr (path v)
    let closed := (path u).append ((Walk.single huv).append q.reverse)
    have hc' := h (root u) closed
    simp only [closed, Walk.odd_append, Walk.single_odd, Walk.odd_reverse, hq] at hc'
    cases hu₀ : (path u).odd <;> cases hv₀ : (path v).odd <;>
      cases huv₀ : S.positive u v <;> simp_all

/-- A signed support is antibalanced exactly when each simple cycle has an even
number of positive edges. -/
theorem antibalanced_iff_cycle_even :
    S.Antibalanced ↔ ∀ (u : V) (p : Walk S u u), p.IsCycle → p.odd = false := by
  rw [S.antibalanced_iff_closed_even]
  constructor
  · intro h u p _
    exact h u p
  · intro h u p
    cases hp : p.odd
    · rfl
    · obtain ⟨v, q, hq⟩ := Walk.exists_shortestBad ⟨u, p, hp⟩
      have he := h v q (q.isCycle_of_isShortestBad hq)
      rw [hq.1] at he
      contradiction

/-- The exact shortest bad cycle lemma, with minimization over all simple bad
cycles of the given signed support. -/
theorem shortest_bad_cycle_is_induced {u : V} (p : Walk S u u)
    (_p_cycle : p.IsCycle) (p_odd : p.odd = true)
    (p_min : ∀ (v : V) (q : Walk S v v), q.IsCycle → q.odd = true → p.length ≤ q.length) :
    p.Induced := by
  have p_shortest : p.IsShortestBad := by
    refine ⟨p_odd, ?_⟩
    intro v q hq
    obtain ⟨w, r, hr⟩ := Walk.exists_shortestBad ⟨v, q, hq⟩
    exact Nat.le_trans (p_min w r (r.isCycle_of_isShortestBad hr) hr.1) (hr.2 v q hq)
  exact p.induced_of_isShortestBad p_shortest

/-- Every non-antibalanced support has a simple induced bad cycle of least length. -/
theorem exists_induced_bad_cycle (h : ¬ S.Antibalanced) :
    ∃ (v : V) (p : Walk S v v), p.IsCycle ∧ p.IsShortestBad ∧ p.Induced := by
  classical
  have hbad : ∃ (v : V) (p : Walk S v v), p.odd = true := by
    by_contra hnone
    apply h
    apply S.antibalanced_iff_closed_even.mpr
    intro v p
    cases hp : p.odd
    · rfl
    · exact (hnone ⟨v, p, hp⟩).elim
  obtain ⟨v, p, hp⟩ := Walk.exists_shortestBad hbad
  exact ⟨v, p, p.isCycle_of_isShortestBad hp, hp, p.induced_of_isShortestBad hp⟩

end Signing
end InverseTrace
