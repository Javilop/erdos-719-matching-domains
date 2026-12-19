import DomPay

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


/-- Conditions inside one connected component of chosen rows with
two lists. No cyclic order has to be chosen. -/
structure Board.Path (b : Board α ι) (I C : Family α) (i : ι) (Y : Finset α)
    (j : ι) (Z : Finset α) : Prop where
  sep : b.Separated
  isDouble : ∀ D ∈ I, b.Double D
  together : ∀ D ∈ I, ∀ l, b.Block l D → b.Linked i l
  together' : ∀ D ∈ I, ∀ l, b.Block l D → b.Linked j l
  left : b.Slot C i Y
  right : b.Slot C j Z
  inside : ∀ D ∈ I, ∀ l, b.Block l D → b.Slot C l ((b.dom l).tail D)
  full : ∀ W, b.Slot C i W → W ≠ Y → W ≠ Z → ∃ D ∈ I, b.Inc i W D

def Board.Roster (b : Board α ι) (A : Family α) (i : ι) (Y : Finset α) :=
  ∀ T ∈ A, b.Entry i Y T

def Alive (I : Family α) (T : Finset α) := ∀ D ∈ I, ¬Touch T D

open scoped Classical in
def remain (I A : Family α) := A.filter (Alive I)

theorem remains : T ∈ remain I A ↔ T ∈ A ∧ Alive I T := by
  classical
  exact mem_filter

theorem Board.Path.uniform (h : b.Path I C i Y j Z) : Uniform 4 I :=
  fun _ m => b.sizes _ (h.isDouble _ m).1.1

theorem Board.absorb (sep : b.Separated) (u : ∀ D ∈ I, b.Double D)
    (rel : ∀ D ∈ I, ∀ l, b.Block l D → b.Linked i l)
    (a : b.Roster A i Y) (dead : ¬(remain I A).Nonempty) : Pay (I ∪ A) I.card := by
  apply prescribe (fun _ m => b.sizes _ (u _ m).1.1)
  · intro T t
    by_contra! deny
    exact dead ⟨_,remains.mpr ⟨t,deny⟩⟩
  intro D g T t U v x z
  exact (a _ t).same_tip (a _ v) sep (u _ g) (rel _ g) x z

theorem Board.Path.crosses (h : b.Path I C i Y j Z) (pk : Packed I) (ne : Y ≠ Z)
    (a : b.Roster A i Y) (c : b.Roster B j Z)
    (x : ∀ T ∈ remain I A, ∀ U ∈ remain I B, Touch T U)
    (u : (remain I A).Nonempty) (v : (remain I B).Nonempty)
    {D : Finset α} (g : D ∈ I)
    (t : T ∈ A) (z : U ∈ B) (w : Touch T D) (l : Touch U D) : False := by
  obtain ⟨S,hs⟩ := u
  obtain ⟨R,hr⟩ := v
  obtain ⟨s,cs⟩ := remains.mp hs
  obtain ⟨r,cr⟩ := remains.mp hr
  have ts : T ≠ S := fun eq => cs _ g (eq ▸ w)
  have ur : U ≠ R := fun eq => cr _ g (eq ▸ l)
  exact ne (Board.last_collision h.sep pk g (h.isDouble _ g)
    (a _ t) (a _ s) ts (c _ z) (c _ r) ur w l (x _ hs _ hr)
    (fun _ m f => cs _ m f.symm) (h.together _ g) (h.together' _ g)
    h.left h.right (h.inside _ g) h.full)

end Sauer.Domains
