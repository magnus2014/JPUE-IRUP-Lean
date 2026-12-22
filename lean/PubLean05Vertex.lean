import PubLean05Classification

namespace PubLean05
open Finset
open scoped BigOperators

/-- Midpoint characterization of a vertex in the rational feasible polytope. -/
def Vertex {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) : Prop :=
  Box x ∧ CoverFeasible A b x ∧
  ∀ u v:Fin n→ℚ, Box u → Box v → CoverFeasible A b u → CoverFeasible A b v →
    (∀ i,x i=(u i+v i)/2) → u=v

theorem vertex_reduced {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (vert:Vertex A b x) : Reduced A b x := by
  classical
  intro v hv
  by_contra hn
  let P := events A b x v
  let Q := events A b x (-v)
  have hp : P.Nonempty := events_nonempty A b x v hn
  have hn' : -v≠0 := by simpa using hn
  have hq : Q.Nonempty := events_nonempty A b x (-v) hn'
  let t:=min (P.min' hp) (Q.min' hq)
  have hp0 : 0<P.min' hp := events_positive A b x v vert.2.1 hv _ (min'_mem _ _)
  have hv' := direction_neg A b x v hv
  have hq0 : 0<Q.min' hq := events_positive A b x (-v) vert.2.1 hv' _ (min'_mem _ _)
  have ht : 0<t := lt_min hp0 hq0
  have hminP (s:ℚ) (hs:s∈events A b x v):t≤s :=
    (min_le_left _ _).trans (min'_le P s hs)
  have hminQ (s:ℚ) (hs:s∈events A b x (-v)):t≤s :=
    (min_le_right _ _).trans (min'_le Q s hs)
  let u:=move x v t
  let w:=move x (-v) t
  have he : u=w := vert.2.2 u w
    (move_box A b x v vert.1 t ht.le hminP)
    (move_box A b x (-v) vert.1 t ht.le hminQ)
    (move_feasible A b x v vert.2.1 t ht.le hminP)
    (move_feasible A b x (-v) vert.2.1 t ht.le hminQ)
    (fun i=>by simp [u,w,move];ring)
  apply hn
  funext i
  have hh := congrFun he i
  have hh' : 2*t*v i=0 := by change x i+t*v i=x i+t*(-v i) at hh;linarith
  rcases mul_eq_zero.mp hh' with h|h
  · have := mul_pos (show (0:ℚ)<2 by norm_num) ht
    linarith
  · exact h

theorem reduced_is_vertex {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) (red:Reduced A b x) : Vertex A b x := by
  refine ⟨box,feas,?_⟩
  intro u v hu hv hfu hfv he
  let d : Fin n→ℚ := u-v
  have hd : Direction A b x d := by
    refine ⟨?_,?_⟩
    · intro i hi
      rcases not_frac_zero_or_one x box i hi with h|h
      · change u i-v i=0
        linarith [he i,(hu i).1,(hv i).1]
      · change u i-v i=0
        linarith [he i,(hu i).2,(hv i).2]
    · intro r hr
      have ha := (mem_filter.mp hr).2
      have hsum : mass x (A r)=(mass u (A r)+mass v (A r))/2 := by
        unfold mass
        simp_rw [he,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib]
        <;> ring
      have h1 := hfu r
      have h2 := hfv r
      change ∑ i∈A r,(u i-v i)=0
      rw [sum_sub_distrib]
      change mass u (A r)-mass v (A r)=0
      linarith
  exact sub_eq_zero.mp (red d hd)

/-- At any rational vertex, fixing integer coordinates gives one of the
eight residual shapes whenever rounding at the residual ceiling fails. -/
theorem vertex_residual_classification {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (vert:Vertex A b x)
    (bad:¬∃ T:Finset (Fin ((fractional x).card)),
      T.card=⌈mass (resX x) univ⌉₊ ∧ CoverGood (resA A x) (resB A b x) T) :
    mass (resX x) univ=(⌈mass (resX x) univ⌉₊:ℚ) ∧
      ResidualClass (resA A x) (resB A b x) (resX x) ⌈mass (resX x) univ⌉₊ := by
  have red := vertex_reduced A b x vert
  have hf := residual_dimension A b x red
  have hac : (active A b x).card≤m := by simpa using card_le_univ (active A b x)
  let z:=resX x
  let h:=⌈mass z univ⌉₊
  have hz:=resX_strict x
  have hzf:=residual_feasible A b x vert.1 vert.2.1
  have hlo : mass z univ≤h := Nat.le_ceil _
  have hle : h≤(fractional x).card := Nat.ceil_le.mpr (by
    have hh := mass_le_card z (fun i=>(hz i).2.le) univ
    simpa using hh)
  have hrank : CoverKernel (resA A x) := fun v hv=>residual_kernel A b x red v (fun r _=>hv r)
  have htight : (fractional x).card=6→∀ r,mass z (resA A x r)=resB A b x r := by
    intro h6 r
    obtain ⟨_,ha⟩ := all_active_of_six A b x red hm h6
    have hr : r∈active A b x := by rw [ha];simp
    have he := (mem_filter.mp hr).2
    rw [residual_mass_partition x vert.1] at he
    change mass z (resA A x r)+((A r∩ones x).card:ℚ)=(b r:ℚ) at he
    simp [resB]
    linarith
  exact residual_obstruction_classification (resA A x) (resB A b x) z h hm (hf.trans hac)
    hz hlo hle hzf hrank htight bad

/-- A feasible rational point can also be reduced to a vertex without
increasing its cost. -/
theorem vertex_exists_below {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) :
    ∃ y:Fin n→ℚ,Vertex A b y ∧ mass y univ≤mass x univ := by
  obtain ⟨y,hy,hfy,hcost,hd⟩ := reduced_exists A b x box feas
  exact ⟨y,reduced_is_vertex A b y hy hfy hd,hcost⟩

end PubLean05
