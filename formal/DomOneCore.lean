import DomSingle

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {M : Family α}

theorem Common.extra (h : Common K F M) (u : U ∈ M) :
    ∃ Z : Finset α, Z.card = 3 ∧ ∀ T ∈ F, ¬K ⊆ T → Touch U T → Z ⊆ T := by
  by_cases all : ∃ p ∈ K, ∀ T ∈ F, ¬K ⊆ T → Touch U T → p ∉ T
  · obtain ⟨p,hp,f⟩ := all
    exact ⟨U.erase p,by rw [card_erase_of_mem (h.fixed _ u hp),h.uniform _ (h.optimum.1 u)],
      fun _ t n w => w.side (h.fixed _ u hp) (f _ t n w)⟩
  push Not at all
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < K.card by rw [h.size]; omega)
  obtain ⟨T,t,f,g,-⟩ := all _ hp
  obtain ⟨q,hq,out⟩ := not_subset.mp f
  obtain ⟨V,v,n,w,qV⟩ := all _ hq
  obtain ⟨z,no,b⟩ := h.outside u hq (h.private_of t f u g) out (h.private_of v n u w) qV
  exact ⟨insert z (U \ K),by rw [card_insert_of_notMem
    (fun a => no (mem_sdiff.mp a).1),h.tail u],
    fun _ x m a => insert_subset (b _ (h.private_of x m u a)) (h.forced u a m)⟩

theorem Common.local_pay (h : Common K F M) (u : U ∈ M) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 ∧
      ∀ T ∈ F, Touch U T → ∃ A ∈ L, A ⊆ T := by
  obtain ⟨Z,sz,f⟩ := h.extra u
  let L := (U \ K).image U.erase
  have k := h.uniform _ (h.optimum.1 u)
  refine ⟨insert Z L,?_,?_,?_⟩
  · intro T t
    rcases mem_insert.mp t with rfl|e
    · exact sz
    obtain ⟨y,m,rfl⟩ := mem_image.mp e
    rw [card_erase_of_mem (mem_sdiff.mp m).1,k]
  · have c : L.card ≤ (U \ K).card := card_image_le
    rw [h.tail u] at c
    exact (card_insert_le _ _).trans (by omega)
  intro T t p
  by_cases sub : K ⊆ T
  · by_cases eq : U = T
    · obtain ⟨x,n⟩ := card_pos.mp (show 0 < (U \ K).card by rw [h.tail u]; omega)
      exact ⟨_,mem_insert_of_mem (mem_image_of_mem U.erase n),by rw [←eq];exact erase_subset ..⟩
    obtain ⟨x,xu,no⟩ := vanish (k.trans (h.uniform _ t).symm) eq
    have d := mem_sdiff.mpr ⟨xu,fun a => no (sub a)⟩
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem U.erase d),p.side xu no⟩
  exact ⟨_,mem_insert_self ..,f _ t sub p⟩

/-- Single common core, with no restriction on compulsory edges. -/
theorem one_core (h : Common K F M) : Pay F (3*M.card) := by
  classical
  have p : ∀ U, ∃ L : Family α, U ∈ M → Uniform 3 L ∧ L.card ≤ 3 ∧
      ∀ T ∈ F, Touch U T → ∃ A ∈ L, A ⊆ T := by
    intro U
    by_cases u : U ∈ M
    · obtain ⟨L,q⟩ := h.local_pay u
      exact ⟨L,fun _ => q⟩
    exact ⟨∅,fun z => (u z).elim⟩
  choose L g using p
  refine ⟨M.biUnion L,?_,?_,?_⟩
  · intro T t
    obtain ⟨U,u,f⟩ := mem_biUnion.mp t
    exact (g _ u).1 T f
  · have z := sum_le_sum (s := M) fun _ m => (g _ m).2.1
    rw [sum_const,smul_eq_mul,mul_comm] at z
    exact card_biUnion_le.trans z
  intro T t
  obtain ⟨U,u,w⟩ := h.optimum.hit t
  obtain ⟨X,p,q⟩ := (g _ u).2.2 _ t w
  exact ⟨_,mem_biUnion.mpr ⟨_,u,p⟩,q⟩

end Sauer.Domains
