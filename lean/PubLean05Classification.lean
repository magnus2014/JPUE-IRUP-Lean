import PubLean05Master

namespace PubLean05
open Finset
open scoped BigOperators

/-- Exact row-set isomorphism: the right-hand sides are retained, and
    a single coordinate equivalence is used for every row. -/
def RowSetIso {m n k:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ)
    (C:Finset (Finset (Fin k)×ℤ)) : Prop :=
  ∃ p:Fin n≃Fin k, univ.image (fun r=>((A r).map p.toEmbedding,b r))=C

def P4Rows : Finset (Finset (Fin 4)×ℤ) :=
  ((univ:Finset (Fin 4)).powersetCard 2).image (fun e=>(e,1))
def P6Rows : Finset (E×ℤ) := PubLean04B.forwardRows.image (fun e=>(eᶜ,1))
def P6DualRows : Finset (E×ℤ) := PubLean04B.forwardRows.image (fun e=>(e,2))
def decode (a:PubLean02.Colored) : E×ℤ := if a.1 then (a.2,1) else (a.2ᶜ,2)
def CRows (k:Fin 5) : Finset (E×ℤ) := (PubLean02.graphRep k).image decode

/-- Ordinary variable/row permutations, not complement equivalence.
    The two six-column peripheral representatives use the orientation
    fixed by PUB-LEAN-04B. They are isomorphic to the manuscript rows. -/
def ResidualClass {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ)
    (x:Fin n→ℚ) (h:ℕ) : Prop :=
  m=6 ∧
  ((n=4 ∧ h=2 ∧ x=(fun _=>1/2) ∧ RowSetIso A b P4Rows) ∨
   (n=6 ∧ h=2 ∧ x=(fun _=>1/3) ∧ RowSetIso A b P6Rows) ∨
   (n=6 ∧ h=4 ∧ x=(fun _=>2/3) ∧ RowSetIso A b P6DualRows) ∨
   (n=6 ∧ h=3 ∧ x=(fun _=>1/2) ∧ ∃ k:Fin 5,RowSetIso A b (CRows k)))

lemma map_compl_equiv {n:ℕ} (e:Finset (Fin n)) (p:Equiv.Perm (Fin n)) :
    eᶜ.map p.toEmbedding=(e.map p.toEmbedding)ᶜ := by
  ext i
  have he (S:Finset (Fin n)) : i∈S.map p.toEmbedding ↔ p.symm i∈S := by
    constructor
    · intro hi
      obtain ⟨j,hj,h⟩ := mem_map.mp hi
      change p j=i at h
      rw [←h,p.symm_apply_apply]
      exact hj
    · intro hi
      exact mem_map.mpr ⟨p.symm i,hi,p.apply_symm_apply i⟩
  rw [he,mem_compl,mem_compl,he]

lemma P4_compl : ((univ:Finset (Fin 4)).powersetCard 2).image (fun e=>(eᶜ,(1:ℤ)))=P4Rows := by decide

theorem peripheral_forward_class {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (hn:n≤6) (h4:4≤n) (hx:Strict x) (total:mass x univ=2)
    (feas:CoverFeasible A b x) (rank:CoverKernel A)
    (bad:¬∃ T:Finset (Fin n),T.card=2 ∧ CoverGood A b T) : ResidualClass A b x 2 := by
  obtain ⟨hm6,hb,ht,hcard,hmeet⟩ := forward_packing A b x hm hx total feas bad
  subst m
  have hrows (r:Fin 6) : load (forwardU A) x r=1 := by rw [load_forward A x total,ht,hb];norm_num
  have hrank := forward_kernel A rank hcard
  have hinj := packing_injective (forwardU A) hrank
  obtain ⟨hcases,_⟩ := packing_weights (forwardU A) x h4 hn hx total hcard hmeet hrows hrank
  refine ⟨rfl,?_⟩
  rcases hcases with h|h
  · subst n
    obtain ⟨hxval,hshape⟩ := PubLean04B.peripheral_four_classification (forwardU A) x hcard hinj hmeet (fun i=>(hx i).1) total hrows
    left
    refine ⟨rfl,rfl,hxval,⟨Equiv.refl _,?_⟩⟩
    have hh := congrArg (fun S:Finset (Finset (Fin 4))=>S.image (fun e=>(eᶜ,(1:ℤ)))) hshape
    dsimp only at hh
    rw [P4_compl] at hh
    rw [image_image] at hh
    have he (r:Fin 6) : PubLean04B.row (forwardU A) r=(A r)ᶜ := row_forward A r
    simp [Function.comp_def,he] at hh
    simpa [hb] using hh
  · subst n
    obtain ⟨hxval,p,hshape⟩ := PubLean04B.peripheral_six_classification (forwardU A) x hcard hinj hmeet (fun i=>(hx i).1) total hrows hrank
    right; left
    refine ⟨rfl,rfl,hxval,⟨p.symm,?_⟩⟩
    have hh := congrArg (fun S:Finset E=>S.image (fun e=>(eᶜ,(1:ℤ)))) hshape
    dsimp only at hh
    change _=P6Rows at hh
    rw [image_image] at hh
    have he (r:Fin 6) : (PubLean04B.row (fun j=>forwardU A (p j)) r)ᶜ=(A r).map p.symm.toEmbedding := by
      rw [PubLean04B.row_perm]
      have hrow : PubLean04B.row (forwardU A) r=(A r)ᶜ := row_forward A r
      rw [hrow,map_compl_equiv,compl_compl]
    simp [Function.comp_def,he] at hh
    simpa [hb] using hh

theorem peripheral_backward_class {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ) (x:Fin n→ℚ)
    (hm:m≤6) (hn:n≤6) (h4:4≤n) (hx:Strict x) (total:mass x univ=(n:ℚ)-2)
    (feas:CoverFeasible A b x) (rank:CoverKernel A)
    (bad:¬∃ T:Finset (Fin n),T.card=n-2 ∧ CoverGood A b T) : ResidualClass A b x (n-2) := by
  obtain ⟨hm6,hb,ht,hcard,hmeet⟩ := backward_packing A b x hm hx (by omega) total feas bad
  subst m
  let z:Fin n→ℚ:=fun i=>1-x i
  have hz : Strict z := fun i=>by dsimp [z]; constructor <;> linarith [(hx i).1,(hx i).2]
  have htotal : mass z univ=2 := by unfold mass z; rw [sum_sub_distrib]; simp [mass] at total ⊢; linarith
  have hrows (r:Fin 6) : load (backwardU A) z r=1 := by
    change load (backwardU A) (fun i=>1-x i) r=1 at *
    rw [load_backward,ht]
    have hh : (b r:ℚ)=((A r).card:ℚ)-1 := by exact_mod_cast hb r
    linarith
  have hrank := backward_kernel A rank
  have hinj := packing_injective (backwardU A) hrank
  obtain ⟨hcases,_⟩ := packing_weights (backwardU A) z h4 hn hz htotal hcard hmeet hrows hrank
  refine ⟨rfl,?_⟩
  rcases hcases with h|h
  · subst n
    obtain ⟨hzval,hshape⟩ := PubLean04B.peripheral_four_classification (backwardU A) z hcard hinj hmeet (fun i=>(hz i).1) htotal hrows
    have hxval : x=(fun _=>1/2) := by funext i;have he := congrFun hzval i;change 1-x i=1/2 at he;linarith
    have hc (r:Fin 6) : (A r).card=2 := by
      have hh := PubLean04B.row_card_constant (backwardU A) z hrows 2 (by decide) hzval r
      change (packRow (backwardU A) r).card=2 at hh
      simpa [row_backward] using hh
    have hb1 (r:Fin 6) : b r=1 := by rw [hb,hc];norm_num
    left
    refine ⟨rfl,by decide,hxval,⟨Equiv.refl _,?_⟩⟩
    have hh := congrArg (fun S:Finset (Finset (Fin 4))=>S.image (fun e=>(e,(1:ℤ)))) hshape
    dsimp only at hh
    change _=P4Rows at hh
    rw [image_image] at hh
    have he (r:Fin 6) : PubLean04B.row (backwardU A) r=A r := row_backward A r
    simp [Function.comp_def,he] at hh
    simpa [hb1] using hh
  · subst n
    obtain ⟨hzval,p,hshape⟩ := PubLean04B.peripheral_six_classification (backwardU A) z hcard hinj hmeet (fun i=>(hz i).1) htotal hrows hrank
    have hxval : x=(fun _=>2/3) := by funext i;have he := congrFun hzval i;change 1-x i=1/3 at he;linarith
    have hc (r:Fin 6) : (A r).card=3 := by
      have hh := PubLean04B.row_card_constant (backwardU A) z hrows 3 (by decide) hzval r
      change (packRow (backwardU A) r).card=3 at hh
      simpa [row_backward] using hh
    have hb2 (r:Fin 6) : b r=2 := by rw [hb,hc];norm_num
    right;right;left
    refine ⟨rfl,by decide,hxval,⟨p.symm,?_⟩⟩
    have hh := congrArg (fun S:Finset E=>S.image (fun e=>(e,(2:ℤ)))) hshape
    dsimp only at hh
    change _=P6DualRows at hh
    rw [image_image] at hh
    have he (r:Fin 6) : PubLean04B.row (fun j=>backwardU A (p j)) r=(A r).map p.symm.toEmbedding := by
      rw [PubLean04B.row_perm]
      have hh : PubLean04B.row (backwardU A) r=A r := row_backward A r
      rw [hh]
    simp [Function.comp_def,he] at hh
    simpa [hb2] using hh

lemma central_code (S:System) (even:∀ r∈S,(r.1.card=2 ∧ r.2=1) ∨ (r.1.card=4 ∧ r.2=2)) (p:Equiv.Perm V) :
    S.image (fun r=> (r.1.map p.toEmbedding,(r.2:ℤ))) =
    ((PubLean02.colored (PubLean03.blueEdges S) (PubLean03.redEdges S)).image (fun a=>(a.1,a.2.map p.toEmbedding))).image decode := by
  classical
  rw [image_image]
  ext q
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    rcases even r hr with h|h
    · have he : r.1∈PubLean03.blueEdges S := mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,h.2⟩,rfl⟩
      have hc : (true,r.1)∈PubLean02.colored (PubLean03.blueEdges S) (PubLean03.redEdges S) :=
        (PubLean02.colored_mem _ _ _).mpr (Or.inl ⟨rfl,he⟩)
      exact mem_image.mpr ⟨_,hc,by simp [Function.comp_def,decode,h.2]⟩
    · have he : r.1ᶜ∈PubLean03.redEdges S := mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,h.2⟩,rfl⟩
      have hc : (false,r.1ᶜ)∈PubLean02.colored (PubLean03.blueEdges S) (PubLean03.redEdges S) :=
        (PubLean02.colored_mem _ _ _).mpr (Or.inr ⟨rfl,he⟩)
      exact mem_image.mpr ⟨_,hc,by simp [Function.comp_def,decode,h.2,map_compl_equiv]⟩
  · intro h
    obtain ⟨⟨c,e⟩,ha,rfl⟩ := mem_image.mp h
    rcases (PubLean02.colored_mem _ _ _).mp ha with ⟨hc,he⟩|⟨hc,he⟩
    · change c=true at hc; subst c
      obtain ⟨r,hr,heq⟩ := mem_image.mp he
      change r.1=e at heq
      have hb := (mem_filter.mp hr).2
      exact mem_image.mpr ⟨r,(mem_filter.mp hr).1,by simp [Function.comp_def,decode,heq,hb]⟩
    · change c=false at hc; subst c
      obtain ⟨r,hr,heq⟩ := mem_image.mp he
      change r.1ᶜ=e at heq
      have hb := (mem_filter.mp hr).2
      exact mem_image.mpr ⟨r,(mem_filter.mp hr).1,by simp [Function.comp_def,decode,←heq,hb,map_compl_equiv]⟩

theorem central_obstruction_class (A:V→E) (b:V→ℤ) (x:V→ℚ)
    (hx:Strict x) (total:mass x univ=3) (tight:∀ r,mass x (A r)=b r)
    (rank:CoverKernel A) (bad:¬∃ T:E,T.card=3 ∧ CoverGood A b T) : ResidualClass A b x 3 := by
  obtain ⟨heven,hxval,p,k,hiso⟩ := central_even_and_orbit A b x hx total tight rank bad
  refine ⟨rfl,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hxval,k,p,?_⟩))⟩
  have hh := central_code (indexedRows A b) heven p
  rw [hiso] at hh
  change _=CRows k at hh
  unfold indexedRows at hh
  rw [image_image] at hh
  have hnon (r:V) : 0≤b r := by
    have h := mass_nonneg x (fun i=>(hx i).1.le) (A r)
    rw [tight] at h
    exact_mod_cast h
  have hb (r:V) : ((b r).toNat:ℤ)=b r := Int.toNat_of_nonneg (hnon r)
  simpa [Function.comp_def,hb] using hh

/-- Complete residual necessity after the active-kernel reduction.
    The class specifies actual covering rows with the original right-hand
    sides, up to a single variable permutation and row-set equality. -/
theorem residual_obstruction_classification {m n:ℕ} (A:Fin m→Finset (Fin n)) (b:Fin m→ℤ)
    (x:Fin n→ℚ) (h:ℕ) (hm:m≤6) (hn:n≤m)
    (hx:Strict x) (hlo:mass x univ≤h) (hle:h≤n) (feas:CoverFeasible A b x)
    (rank:CoverKernel A) (tight:n=6→∀ r,mass x (A r)=b r)
    (bad:¬∃ T:Finset (Fin n),T.card=h ∧ CoverGood A b T) :
    mass x univ=h ∧ ResidualClass A b x h := by
  obtain ⟨h2,h2n⟩ := obstruction_interior A b x h hx hlo hle feas bad
  obtain ⟨hm6,ht,_,_,_⟩ := residual_obstruction_rounding A b x h hm hn hx hlo hle feas rank tight bad
  refine ⟨ht,?_⟩
  have hc : h=2 ∨ h=n-2 ∨ (n=6 ∧ h=3) := by omega
  rcases hc with h0|h1|⟨hn6,hh3⟩
  · subst h
    exact peripheral_forward_class A b x hm (hn.trans hm) (by omega) hx ht feas rank bad
  · subst h
    have hcast : ((n-2:ℕ):ℚ)=(n:ℚ)-2 := by rw [Nat.cast_sub (show 2≤n by omega)]; norm_num
    exact peripheral_backward_class A b x hm (hn.trans hm) (by omega) hx (ht.trans hcast) feas rank bad
  · subst n h m
    exact central_obstruction_class A b x hx ht (tight rfl) rank bad
end PubLean05
