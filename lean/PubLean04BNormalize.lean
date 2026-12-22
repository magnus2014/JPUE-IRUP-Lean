import PubLean04BBridge

namespace PubLean04B
open Finset
open scoped BigOperators
abbrev V := Fin 6
abbrev E := Finset V

lemma matching_partner (U : V → Finset R) (hmatch : ∀ i,(neigh U i).card=1) :
    ∃ f : V → V, (∀ i, neigh U i={f i}) ∧ (∀ i,f (f i)=i) ∧ (∀ i,f i≠i) := by
  classical
  have he (i:V) := card_eq_one.mp (hmatch i)
  choose f hf using he
  refine ⟨f,hf,?_,?_⟩
  · intro i
    have hm : f i∈neigh U i := by rw [hf]; simp
    have hback := (neigh_symm U i (f i)).mp hm
    rw [hf] at hback
    simpa [eq_comm] using hback
  · intro i heq
    have hn := neigh_self U i
    rw [hf,heq] at hn
    simp at hn

/-- A fixed-point-free involution on six vertices is a permutation of
    the three canonical pairs. -/
theorem normalize_involution (f : V→V) (inv : ∀ i,f (f i)=i) (no : ∀ i,f i≠i) :
    ∃ p : Equiv.Perm V,
      f (p 0)=p 1 ∧ f (p 1)=p 0 ∧ f (p 2)=p 3 ∧ f (p 3)=p 2 ∧
      f (p 4)=p 5 ∧ f (p 5)=p 4 := by
  classical
  let a : V := 0
  let b := f a
  have hba : b≠a := no a
  let S : E := {a,b}
  have hS : S.card=2 := card_pair (Ne.symm hba)
  have hc : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,hS]; decide)
  obtain ⟨c,hc⟩ := hc
  have hcs : c∉S := mem_compl.mp hc
  let d := f c
  have hdc : d≠c := no c
  have hds : d∉S := by
    intro hd
    simp [S] at hd
    rcases hd with h|h
    · have h' : c=b := by calc
        c = f d := (inv c).symm
        _ = b := by rw [h]
      exact hcs (by simp [S,h'])
    · have h' : c=a := by calc
        c = f d := (inv c).symm
        _ = a := by rw [h]; exact inv a
      exact hcs (by simp [S,h'])
  let T : E := insert c (insert d S)
  have hct : c∉insert d S := by simp [Ne.symm hdc,hcs]
  have hT : T.card=4 := by rw [show T=insert c (insert d S) from rfl, card_insert_of_not_mem hct,card_insert_of_not_mem hds,hS]
  have ht : Tᶜ.Nonempty := card_pos.mp (by rw [card_compl,hT]; decide)
  obtain ⟨e,he⟩ := ht
  have het : e∉T := mem_compl.mp he
  let g := f e
  have hge : g≠e := no e
  have hgt : g∉T := by
    intro hg
    simp [T,S] at hg
    have h' : e=f g := (inv e).symm
    rcases hg with h|h|h|h
    · exact het (by rw [h',h]; simp [T,d])
    · exact het (by rw [h',h]; simp [T,d,inv])
    · exact het (by rw [h',h]; simp [T,S,b])
    · exact het (by rw [h',h]; simp [T,S,b,inv])
  have hd' : d≠a ∧ d≠b := by simpa [S] using hds
  have hc' : c≠a ∧ c≠b := by simpa [S] using hcs
  have he' : e≠c ∧ e≠d ∧ e≠a ∧ e≠b := by simpa [T,S] using het
  have hg' : g≠c ∧ g≠d ∧ g≠a ∧ g≠b := by simpa [T,S] using hgt
  let w : V→V := ![a,b,c,d,e,g]
  have hinj : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [w] at h ⊢
    all_goals exfalso
    all_goals first
      | exact hba h
      | exact hba h.symm
      | exact hc'.1 h
      | exact hc'.1 h.symm
      | exact hc'.2 h
      | exact hc'.2 h.symm
      | exact hd'.1 h
      | exact hd'.1 h.symm
      | exact hd'.2 h
      | exact hd'.2 h.symm
      | exact hdc h
      | exact hdc h.symm
      | exact he'.1 h
      | exact he'.1 h.symm
      | exact he'.2.1 h
      | exact he'.2.1 h.symm
      | exact he'.2.2.1 h
      | exact he'.2.2.1 h.symm
      | exact he'.2.2.2 h
      | exact he'.2.2.2 h.symm
      | exact hg'.1 h
      | exact hg'.1 h.symm
      | exact hg'.2.1 h
      | exact hg'.2.1 h.symm
      | exact hg'.2.2.1 h
      | exact hg'.2.2.1 h.symm
      | exact hg'.2.2.2 h
      | exact hg'.2.2.2 h.symm
      | exact hge h
      | exact hge h.symm
  let p : Equiv.Perm V := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hinj)
  refine ⟨p,?_,?_,?_,?_,?_,?_⟩
  · change f a=b; rfl
  · change f b=a; exact inv a
  · change f c=d; rfl
  · change f d=c; exact inv c
  · change f e=g; rfl
  · change f g=e; exact inv e

def standardPartner : V→V := ![1,0,3,2,5,4]

theorem normalize_matching (U : V→Finset R) (hmatch : ∀ i,(neigh U i).card=1) :
    ∃ p : Equiv.Perm V, ∀ i, neigh (fun j=>U (p j)) i={standardPartner i} := by
  obtain ⟨f,hf,hinv,hno⟩ := matching_partner U hmatch
  obtain ⟨p,h0,h1,h2,h3,h4,h5⟩ := normalize_involution f hinv hno
  have hp (i:V) : f (p i)=p (standardPartner i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  refine ⟨p,?_⟩
  intro i
  ext j
  have he : j∈neigh (fun k=>U (p k)) i ↔ p j ∈ neigh U (p i) := by simp [neigh,p.injective.ne_iff]
  rw [he,hf,hp]
  simp
end PubLean04B
