import DomDeck

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

variable {d : Deck α}

theorem force_equal (h : X.card = 2) (c : Y.card = 3) (z : Z.card = 3)
    (u : U.card = 2) (e : U ≠ X) (xy : X ⊆ Y) (xz : X ⊆ Z)
    (uy : U ⊆ Y) (uz : U ⊆ Z) : Y = Z := by
  obtain ⟨a,au,ax⟩ := vanish (u.trans h.symm) e
  have b := card_insert_of_notMem ax
  have k := eq_of_subset_of_card_le (insert_subset (uy au) xy) (by omega)
  exact k.symm.trans (eq_of_subset_of_card_le (insert_subset (uz au) xz) (by omega))

/-- The two-position bound of section 3, also for pairs absent from
the graph. Use one matching that omits the pair. -/
theorem Deck.two_positions (e : E.card = 2) (x : d.Force X) (y : d.Force Y)
    (z : d.Force Z) (ex : E ⊆ X) (ey : E ⊆ Y) (ez : E ⊆ Z) :
    X = Y ∨ X = Z ∨ Y = Z := by
  obtain ⟨M,m,off⟩ := d.omitPair E
  obtain ⟨L,l,ll⟩ := x.2.2 _ m
  obtain ⟨U,u,uu⟩ := y.2.2 _ m
  obtain ⟨V,v,vv⟩ := z.2.2 _ m
  obtain ⟨a,ae,al⟩ := outside_one e x.1 ex ll (d.sizes _ m _ l)
  obtain ⟨b,be,bu⟩ := outside_one e y.1 ey uu (d.sizes _ m _ u)
  obtain ⟨c,ce,cv⟩ := outside_one e z.1 ez vv (d.sizes _ m _ v)
  have same {S T : Finset α} (s : S ∈ M) (t : T ∈ M)
      (w : α) (ws : w ∈ S) (wt : w ∈ T) : S = T :=
    Classical.byContradiction fun ne => disjoint_left.mp (d.matching _ m _ s _ t ne) ws wt
  rcases repeat_three e.le ae be ce with ab|ac|bc
  · subst b
    obtain rfl := same l u a al bu
    exact .inl (force_equal e x.1 y.1 (d.sizes _ m _ l) (by rintro rfl; contradiction)
      ex ey ll uu)
  · subst c
    obtain rfl := same l v a al cv
    exact .inr (.inl (force_equal e x.1 z.1 (d.sizes _ m _ l) (by rintro rfl; contradiction)
      ex ez ll vv))
  · subst c
    obtain rfl := same u v b bu cv
    exact .inr (.inr (force_equal e y.1 z.1 (d.sizes _ m _ u) (by rintro rfl; contradiction)
      ey ez uu vv))

theorem union_three (h : X.card = 3) (k : Y.card = 3) (t : Touch X Y)
    (ne : X ≠ Y) : (X ∪ Y).card = 4 := by
  have b := t.1
  have c := card_sdiff_add_card_inter X Y
  have q := card_union_add_card_inter X Y
  obtain ⟨x,hx,xn⟩ := vanish (h.trans k.symm) ne
  have f := card_pos.mpr (show (X \ Y).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,xn⟩⟩)
  omega

theorem touch_inside_four (v : V.card = 4) (x : X.card = 3) (y : Y.card = 3)
    (a : X ⊆ V) (b : Y ⊆ V) : Touch X Y := by
  have u := card_le_card (union_subset a b)
  have q := card_union_add_card_inter X Y
  have c := card_sdiff_add_card_inter X Y
  have f := card_sdiff_comm (x.trans y.symm)
  constructor <;> omega

end Sauer.Domains
