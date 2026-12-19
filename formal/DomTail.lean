import DomOffers

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

variable {d : Deck α}

theorem Deck.Exposed (k : T.card = 4) (h : d.Uses T)
    (miss : ∀ L ∈ d.initial, ¬ L ⊆ T) :
    ∃ p ∈ d.core, ∃ q ∈ d.core, p ≠ q ∧
      T = insert p (d.tail T) ∧ d.Force (d.tail T) ∧ q ∉ T := by
  obtain ⟨e,he,t⟩ := h _ d.chosen_mem
  have nc : ¬d.core ⊆ T := by
    intro inc
    have le : ¬e ⊆ d.row e \ T := by
      intro u
      have b := (card_le_card u).trans t.2
      rw [d.sizes _ d.chosen_mem _ he] at b
      omega
    obtain ⟨v,hv,z⟩ := not_subset.mp le
    have vt : v ∈ T := Classical.byContradiction fun g =>
      z (mem_sdiff.mpr ⟨mem_union_right _ hv,g⟩)
    exact miss (d.vertexFace v) (mem_image.mpr
      ⟨_,mem_biUnion.mpr ⟨_,he,hv⟩,rfl⟩) (insert_subset vt inc)
  obtain ⟨q,hq,out⟩ := not_subset.mp nc
  obtain ⟨p,hp,pq⟩ : ∃ p ∈ d.core, p ≠ q := by
    by_contra! hq'
    have one : d.core ⊆ {q} := fun a ha => mem_singleton.mpr (hq' a ha)
    have z := card_le_card one
    rw [d.two,card_singleton] at z
    omega
  have pt := t.symm.keep (mem_union_left e hq) out (mem_union_left e hp) pq
  have repr : T = insert p (d.tail T) := by
    ext a
    simp only [tail,mem_insert,mem_sdiff]
    constructor
    · intro u
      by_cases eq : a = p
      · exact .inl eq
      exact .inr ⟨u,fun c => (Deck.tips hp hq pq c).elim eq fun b => out (b ▸ u)⟩
    rintro (rfl|u)
    · exact pt
    exact u.1
  have dis : Disjoint d.core (d.tail T) := disjoint_left.mpr
    fun _ c y => (mem_sdiff.mp y).2 c
  have card : (d.tail T).card = 3 := by
    have eq := congrArg Finset.card repr
    rw [card_insert_of_notMem (fun y => disjoint_left.mp dis hp y)] at eq
    omega
  refine ⟨p,hp,q,hq,pq,repr,⟨card,dis,?_⟩,out⟩
  intro M m
  obtain ⟨f,u,v⟩ := h _ m
  refine ⟨f,u,?_⟩
  intro a aIn
  have ac : a ∉ d.core := fun c => disjoint_left.mp (d.outside _ m _ u) c aIn
  exact mem_sdiff.mpr ⟨v.symm.keep (mem_union_left f hq) out (mem_union_right _ aIn)
    (fun eq => ac (eq.symm ▸ hq)),ac⟩

theorem Deck.touch_edge (g : d.Force X) (pIn : p ∈ d.core)
    (m : A ∈ d.offers) (e : E ∈ A) :
    Touch (insert p X) (d.row E) ↔ E ⊆ X := by
  have sz := d.sizes _ m _ e
  have tc : (insert p X).card = 4 := by rw [card_insert_of_notMem (g.out pIn),g.1]
  constructor
  · intro h a u
    by_contra out
    have ac : a ∉ d.core := fun l => disjoint_left.mp (d.outside _ m _ e) l u
    have at' : a ∉ insert p X :=
      fun z => (mem_insert.mp z).elim (fun b => ac (b.symm ▸ pIn)) out
    have sub : d.core ⊆ {p} := by
      intro q c
      have L := h.symm.keep (mem_union_right _ u) at' (mem_union_left _ c)
        (fun eq => ac (eq ▸ c))
      exact mem_singleton.mpr ((mem_insert.mp L).resolve_right (g.out c))
    have z := card_le_card sub
    rw [d.two,card_singleton] at z
    omega
  intro ex
  exact touching_face (tc.trans (Deck.card_row m e).symm)
    (by rw [card_insert_of_notMem (fun a => g.out pIn (ex a)),sz,tc])
    (insert_subset_insert p ex)
    (insert_subset (mem_union_left _ pIn) subset_union_right)

end Sauer.Domains
