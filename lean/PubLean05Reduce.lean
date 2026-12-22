import PubLean05Cover

namespace PubLean05
open Finset
open scoped BigOperators

def fractional {n:ℕ} (x:Fin n→ℚ) : Finset (Fin n) := univ.filter (fun i=>0<x i ∧ x i<1)
def active {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) : Finset (Fin m) :=
  univ.filter (fun r=>mass x (A r)=b r)
def score {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) :=
  (fractional x).card+(m-(active A b x).card)
def Direction {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ) : Prop :=
  (∀ i,i∉fractional x→v i=0) ∧ (∀ r,r∈active A b x→mass v (A r)=0)
def Reduced {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ) : Prop :=
  ∀ v,Direction A b x v → v=0
def move {n:ℕ} (x v:Fin n→ℚ) (t:ℚ) : Fin n→ℚ := fun i=>x i+t*v i
def coordEvent {n:ℕ} (x v:Fin n→ℚ) (i:Fin n) : ℚ :=
  if 0<v i then (1-x i)/v i else x i/(-v i)
def rowEvent {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ) (r:Fin m) : ℚ :=
  (mass x (A r)-(b r:ℚ))/(-mass v (A r))
def events {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ) : Finset ℚ :=
  ((univ.filter (fun i=>v i≠0)).image (coordEvent x v)) ∪
  ((univ.filter (fun r=>mass v (A r)<0)).image (rowEvent A b x v))

lemma mass_move {n:ℕ} (x v:Fin n→ℚ) (t:ℚ) (S:Finset (Fin n)) :
    mass (move x v t) S=mass x S+t*mass v S := by
  unfold mass move
  rw [Finset.sum_add_distrib,Finset.mul_sum]

lemma direction_neg {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ)
    (hv:Direction A b x v) : Direction A b x (-v) := by
  refine ⟨?_,?_⟩
  · intro i hi; simp [hv.1 i hi]
  · intro r hr
    change (∑ i∈A r,-v i)=0
    rw [Finset.sum_neg_distrib]
    change -mass v (A r)=0
    simp [hv.2 r hr]

lemma nonzero_coord {n:ℕ} (v:Fin n→ℚ) (hne:v≠0) : ∃ i,v i≠0 := by
  by_contra! h
  exact hne (funext h)

lemma events_nonempty {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ)
    (hne:v≠0) : (events A b x v).Nonempty := by
  obtain ⟨i,hi⟩ := nonzero_coord v hne
  refine ⟨coordEvent x v i,mem_union_left _ (mem_image_of_mem _ ?_)⟩
  simp [hi]

lemma events_positive {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ)
    (feas:CoverFeasible A b x) (hv:Direction A b x v) (s:ℚ) (hs:s∈events A b x v) :
    0<s := by
  rcases mem_union.mp hs with hc|hr
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have hvi := (mem_filter.mp hi).2
    have hfi : i∈fractional x := by
      by_contra hh; exact hvi (hv.1 i hh)
    have hxi := (mem_filter.mp hfi).2
    unfold coordEvent
    split_ifs with hp
    · exact div_pos (sub_pos.mpr hxi.2) hp
    · exact div_pos hxi.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hvi))
  · obtain ⟨r,hrf,rfl⟩ := mem_image.mp hr
    have hvr := (mem_filter.mp hrf).2
    have hra : r∉active A b x := by
      intro hh; rw [hv.2 r hh] at hvr; exact (lt_irrefl _ hvr)
    have hslack : (b r:ℚ)<mass x (A r) := by
      apply lt_of_le_of_ne (feas r)
      intro he; exact hra (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
    exact div_pos (sub_pos.mpr hslack) (neg_pos.mpr hvr)

lemma move_box {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ)
    (box:Box x) (t:ℚ) (ht:0≤t)
    (hmin:∀ s∈events A b x v,t≤s) : Box (move x v t) := by
  intro i
  by_cases hp : 0<v i
  · have hb := hmin (coordEvent x v i)
      (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne_of_gt hp⟩)))
    unfold coordEvent at hb
    rw [if_pos hp] at hb
    have hbound := (le_div_iff₀ hp).mp hb
    have hnon := mul_nonneg ht hp.le
    unfold move
    constructor <;> linarith [(box i).1]
  · by_cases hz:v i=0
    · simpa [move,hz] using box i
    · have hneg : v i<0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      have hb := hmin (coordEvent x v i)
        (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩)))
      unfold coordEvent at hb
      rw [if_neg hp] at hb
      have hbound := (le_div_iff₀ (neg_pos.mpr hneg)).mp hb
      have hnon := mul_nonpos_of_nonneg_of_nonpos ht hneg.le
      unfold move
      constructor <;> linarith [(box i).2]

lemma move_feasible {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ)
    (feas:CoverFeasible A b x) (t:ℚ) (ht:0≤t)
    (hmin:∀ s∈events A b x v,t≤s) : CoverFeasible A b (move x v t) := by
  intro r
  rw [mass_move]
  by_cases hv:0≤mass v (A r)
  · linarith [feas r,mul_nonneg ht hv]
  · have hn := lt_of_not_ge hv
    have hb := hmin (rowEvent A b x v r)
      (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hn⟩)))
    unfold rowEvent at hb
    have hbound := (le_div_iff₀ (neg_pos.mpr hn)).mp hb
    linarith

lemma step_progress {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x v:Fin n→ℚ)
    (box:Box x) (feas:CoverFeasible A b x) (hv:Direction A b x v) (hne:v≠0)
    (hm:mass v univ≤0) :
    ∃ y:Fin n→ℚ, Box y ∧ CoverFeasible A b y ∧ mass y univ≤mass x univ ∧
      score A b y<score A b x := by
  classical
  let P := events A b x v
  have hp : P.Nonempty := events_nonempty A b x v hne
  let t := P.min' hp
  have htm : t∈P := Finset.min'_mem P hp
  have ht : 0<t := events_positive A b x v feas hv t htm
  have hmin (s:ℚ) (hs:s∈events A b x v):t≤s := Finset.min'_le P s hs
  let y := move x v t
  have hybox := move_box A b x v box t ht.le hmin
  have hyfeas := move_feasible A b x v feas t ht.le hmin
  have hycost : mass y univ≤mass x univ := by
    unfold y; rw [mass_move]; linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hm]
  have hfrac : fractional y⊆fractional x := by
    intro i hi
    by_contra hn
    have hvi := hv.1 i hn
    have he : y i=x i := by simp [y,move,hvi]
    have hy := (mem_filter.mp hi).2
    rw [he] at hy
    exact hn (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have hact : active A b x⊆active A b y := by
    intro r hr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold y
    rw [mass_move,hv.2 r hr,mul_zero,add_zero]
    exact (mem_filter.mp hr).2
  have hfc := Finset.card_le_card hfrac
  have hac := Finset.card_le_card hact
  have hcard (z:Fin n→ℚ) : (active A b z).card≤m := by simpa using Finset.card_le_univ (active A b z)
  have hax := hcard x
  have hay := hcard y
  refine ⟨y,hybox,hyfeas,hycost,?_⟩
  unfold score
  change t∈events A b x v at htm
  rcases mem_union.mp htm with hco|hro
  · obtain ⟨i,hi,he⟩ := mem_image.mp hco
    have hvi := (mem_filter.mp hi).2
    have hix : i∈fractional x := by by_contra h; exact hvi (hv.1 i h)
    have hiy : i∉fractional y := by
      intro hf
      have hh := (mem_filter.mp hf).2
      change 0<move x v t i ∧ move x v t i<1 at hh
      unfold move at hh
      rw [←he] at hh
      unfold coordEvent at hh
      by_cases hpv:0<v i
      · rw [if_pos hpv,div_mul_cancel₀ _ (ne_of_gt hpv)] at hh
        linarith [hh.2]
      · rw [if_neg hpv] at hh
        have hprod : x i/(-v i)*v i= -x i := by field_simp [hvi] <;> ring
        rw [hprod] at hh
        linarith [hh.1]
    have hstrict : fractional y⊂fractional x :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hfrac,fun eq=>hiy (eq.symm ▸ hix)⟩
    have hlt := Finset.card_lt_card hstrict
    omega
  · obtain ⟨r,hr,he⟩ := mem_image.mp hro
    have hn := (mem_filter.mp hr).2
    have hnot : r∉active A b x := by intro hh; rw [hv.2 r hh] at hn; exact lt_irrefl _ hn
    have hnew : r∈active A b y := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      unfold y
      rw [mass_move,←he,rowEvent]
      have hprod : ((mass x (A r)-(b r:ℚ))/(-mass v (A r)))*mass v (A r)=
          -(mass x (A r)-(b r:ℚ)) := by field_simp [ne_of_lt hn]; ring
      rw [hprod]
      ring
    have hstrict : active A b x⊂active A b y :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hact,fun eq=>hnot (eq ▸ hnew)⟩
    have hlt := Finset.card_lt_card hstrict
    omega

/-- Finite descent: from any feasible rational point, find a point
    with no nonzero active-kernel direction, without increasing its cost. -/
theorem reduced_exists {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ)
    (x:Fin n→ℚ) (box:Box x) (feas:CoverFeasible A b x) :
    ∃ y:Fin n→ℚ, Box y ∧ CoverFeasible A b y ∧ mass y univ≤mass x univ ∧ Reduced A b y := by
  classical
  suffices H : ∀ k:ℕ, ∀ z:Fin n→ℚ, score A b z=k → Box z → CoverFeasible A b z →
      ∃ y:Fin n→ℚ, Box y ∧ CoverFeasible A b y ∧ mass y univ≤mass z univ ∧ Reduced A b y by
    exact H _ x rfl box feas
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hk hz hf
    by_cases h : Reduced A b z
    · exact ⟨z,hz,hf,le_rfl,h⟩
    · unfold Reduced at h
      push_neg at h
      obtain ⟨v,hv,hne⟩ := h
      have hstep : ∃ y:Fin n→ℚ, Box y ∧ CoverFeasible A b y ∧ mass y univ≤mass z univ ∧
          score A b y<score A b z := by
        by_cases hm:mass v univ≤0
        · exact step_progress A b z v hz hf hv hne hm
        · have hv' := direction_neg A b z v hv
          have hn' : -v≠0 := by simpa using hne
          have hm' : mass (-v) univ≤0 := by change (∑ i:Fin n,-v i)≤0; rw [Finset.sum_neg_distrib]; change -mass v univ≤0; linarith
          exact step_progress A b z (-v) hz hf hv' hn' hm'
      obtain ⟨w,hw,hfw,hcost,hscore⟩ := hstep
      obtain ⟨y,hy,hfy,hwy,hred⟩ := ih (score A b w) (by omega) w rfl hw hfw
      exact ⟨y,hy,hfy,hwy.trans hcost,hred⟩
end PubLean05
