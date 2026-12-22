import PubLean05Vertex

namespace PubLean05
open Finset
open scoped BigOperators

def RatOptimal {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) : Prop :=
  Box x ∧ CoverFeasible A b x ∧ ∀ y,Box y→CoverFeasible A b y→mass x univ≤mass y univ

lemma vertex_signature_inj {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) :
    Function.Injective (fun y : {x:Fin n→ℚ // Vertex A b x} =>
      (fractional y.val,ones y.val,active A b y.val)) := by
  intro u v he
  apply Subtype.ext
  have hf := (Prod.mk.inj he).1
  have ho := (Prod.mk.inj (Prod.mk.inj he).2).1
  have ha := (Prod.mk.inj (Prod.mk.inj he).2).2
  have hf' : fractional u.val=fractional v.val := hf
  have ho' : ones u.val=ones v.val := ho
  have ha' : active A b u.val=active A b v.val := ha
  have hd : Direction A b u.val (u.val-v.val) := by
    refine ⟨?_,?_⟩
    · intro i hi
      have hv : i∉fractional v.val := by rw [←hf'];exact hi
      rcases not_frac_zero_or_one u.val u.property.1 i hi with hu|hu
      · rcases not_frac_zero_or_one v.val v.property.1 i hv with h|h
        · change u.val i-v.val i=0;linarith
        · have hh : i∈ones v.val := by simp [ones,h]
          rw [←ho'] at hh
          simp [ones,hu] at hh
      · have hh : i∈ones u.val := by simp [ones,hu]
        rw [ho'] at hh
        have h := (mem_filter.mp hh).2
        change u.val i-v.val i=0
        linarith
    · intro r hr
      have hr' : r∈active A b v.val := ha' ▸ hr
      have h1 := (mem_filter.mp hr).2
      have h2 := (mem_filter.mp hr').2
      change ∑ i∈A r,(u.val i-v.val i)=0
      rw [sum_sub_distrib]
      change mass u.val (A r)-mass v.val (A r)=0
      linarith
  exact sub_eq_zero.mp (vertex_reduced A b u.val u.property _ hd)

/-- Finite active/bound signatures give existence of a rational optimum,
without an external linear programming or compactness axiom. -/
theorem rational_optimum_exists {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) :
    ∃ y:Fin n→ℚ,Vertex A b y ∧ RatOptimal A b y := by
  classical
  let X := {z:Fin n→ℚ // Vertex A b z}
  letI : Finite X := Finite.of_injective _ (vertex_signature_inj A b)
  letI : Fintype X := Fintype.ofFinite X
  obtain ⟨z,hz,_⟩ := vertex_exists_below A b x box feas
  let W : Finset ℚ := univ.image (fun z:X=>mass z.val univ)
  have he : W.Nonempty := ⟨mass z univ,mem_image.mpr ⟨⟨z,hz⟩,mem_univ _,rfl⟩⟩
  let c:=W.min' he
  have hc : c∈W := min'_mem W he
  obtain ⟨u,_,hu⟩ := mem_image.mp hc
  refine ⟨u.val,u.property,⟨u.property.1,u.property.2.1,?_⟩⟩
  intro y hy hfy
  obtain ⟨v,hv,hcost⟩ := vertex_exists_below A b y hy hfy
  have hm : mass v univ∈W := mem_image.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩
  exact ((show mass u.val univ≤mass v univ by rw [hu];exact min'_le W _ hm)).trans hcost

def indicator {n:ℕ} (T:Finset (Fin n)) (i:Fin n) : ℚ := if i∈T then 1 else 0
lemma indicator_mass {n:ℕ} (T S:Finset (Fin n)) :
    mass (indicator T) S=((T∩S).card:ℚ) := by
  unfold mass indicator
  rw [←sum_filter]
  have h : S.filter (fun i=>i∈T)=T∩S := by ext i; simp [and_comm]
  rw [h];simp
lemma indicator_box {n:ℕ} (T:Finset (Fin n)) : Box (indicator T) := by
  intro i; by_cases h:i∈T <;> norm_num [indicator,h]
lemma indicator_feasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (T:Finset (Fin n))
    (h:CoverGood A b T) : CoverFeasible A b (indicator T) := by
  intro r;rw [indicator_mass];exact_mod_cast h r

theorem integer_optimum_exists {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) :
    ∃ T:Finset (Fin n),CoverGood A b T ∧ ∀ U,CoverGood A b U→T.card≤U.card := by
  classical
  have he : ∃ k:ℕ, ∃ T:Finset (Fin n),CoverGood A b T∧T.card=k :=
    ⟨n,univ,full_good A b x box feas,by simp⟩
  obtain ⟨T,hT,hc⟩ := Nat.find_spec he
  refine ⟨T,hT,?_⟩
  intro U hU
  rw [hc]
  exact Nat.find_min' he ⟨U,hU,rfl⟩

/-- Value of the two attained optima in the bounded rational model. -/
theorem optimal_values {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (box:Box x) (feas:CoverFeasible A b x) :
    ∃ y:Fin n→ℚ,∃ T:Finset (Fin n),RatOptimal A b y ∧ Vertex A b y ∧
      CoverGood A b T ∧ (∀ U,CoverGood A b U→T.card≤U.card) ∧
      mass y univ≤(T.card:ℚ) ∧ (T.card:ℚ)≤mass y univ+1 ∧
      (m≤5→T.card=⌈mass y univ⌉₊) ∧
      (mass y univ<(⌈mass y univ⌉₊:ℚ)→T.card=⌈mass y univ⌉₊) := by
  obtain ⟨y,hv,ho⟩ := rational_optimum_exists A b x box feas
  obtain ⟨T,hT,hmin⟩ := integer_optimum_exists A b x box feas
  have hlo : mass y univ≤(T.card:ℚ) := by
    have hh := ho.2.2 (indicator T) (indicator_box T) (indicator_feasible A b T hT)
    rw [indicator_mass,inter_univ] at hh
    exact hh
  have hceil : ⌈mass y univ⌉₊≤T.card := Nat.ceil_le.mpr hlo
  obtain ⟨U,hU,hcost⟩ := rounding_six A b y hm ho.1 ho.2.1
  have hupper : (T.card:ℚ)≤mass y univ+1 := (by exact_mod_cast hmin U hU : (T.card:ℚ)≤U.card).trans hcost
  refine ⟨y,T,ho,hv,hT,hmin,hlo,hupper,?_,?_⟩
  · intro hm5
    obtain ⟨S,hS,hc⟩ := rounding_five A b y hm5 ho.1 ho.2.1
    exact le_antisymm ((hmin S hS).trans hc) hceil
  · intro hn
    obtain ⟨S,hS,hc⟩ := rounding_six_noninteger A b y hm ho.1 ho.2.1 hn
    exact le_antisymm ((hmin S hS).trans hc) hceil

def sharpA : Fin 6→Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
def sharpB : Fin 6→ℤ := fun _=>1
def sharpX : Fin 4→ℚ := fun _=>1/2
lemma sharp_box : Box sharpX := by intro i;norm_num [sharpX]
lemma sharp_feasible : CoverFeasible sharpA sharpB sharpX := by
  intro r
  have hc : (sharpA r).card=2 := by fin_cases r <;> decide
  norm_num [sharpB,sharpX,mass,hc]
lemma sharp_mass : mass sharpX univ=2 := by norm_num [mass,sharpX,Fin.sum_univ_succ]
lemma sharp_integral_lower : ∀ T:Finset (Fin 4),CoverGood sharpA sharpB T→3≤T.card := by
  unfold CoverGood;decide
lemma sharp_integer_exists : ∃ T:Finset (Fin 4),CoverGood sharpA sharpB T∧T.card=3 := by
  unfold CoverGood;decide
lemma sharp_optimal : RatOptimal sharpA sharpB sharpX := by
  refine ⟨sharp_box,sharp_feasible,?_⟩
  intro y hy hfy
  have h0 := hfy 0
  have h1 := hfy 1
  have h2 := hfy 2
  have h3 := hfy 3
  have h4 := hfy 4
  have h5 := hfy 5
  rw [sharp_mass]
  simp [sharpA,sharpB,mass,Fin.sum_univ_succ] at *
  linarith

theorem sharp_gap :
    RatOptimal sharpA sharpB sharpX ∧
    ∃ T:Finset (Fin 4),CoverGood sharpA sharpB T ∧
      (∀ U,CoverGood sharpA sharpB U→T.card≤U.card) ∧ (T.card:ℚ)-mass sharpX univ=1 := by
  obtain ⟨T,hT,hc⟩ := sharp_integer_exists
  exact ⟨sharp_optimal,⟨T,hT,fun U hU=>hc ▸ sharp_integral_lower U hU,by rw [hc,sharp_mass];norm_num⟩⟩
end PubLean05
