import Dec29FXGeiserOctic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

/-! The order three of the octic and order eight of the seven cubics at a fixed point. -/

namespace ThreeCubesResearch.FX.Geiser
open Finset
variable {R : Type*} [CommRing R] {A : Triple R → Triple R}

theorem shifted_octic (h : quadratic A) {x w : Triple R} {m q : R}
    (hz : join x (A x) (-m) 1 = join x w 0 q) (i : Fin 3) :
    psi A x i = q^3 * (bracket x w (A w) * x i - bracket x w (mixed A x w) * w i) := by
  have pair := paired h x w 1 0 0 q
  rw [show join x w 1 0=x by funext j; simp [join]] at pair
  have e := shift h x m
  dsimp only at e
  rw [e,hz,pair,h x w 0 q]
  simp only [bracket,join,trio]
  ring

theorem shifted_cubic {x w : Triple R} {m q : R}
    (hz : join x (A x) (-m) 1 = join x w 0 q) (p : Triple R) :
    bracket x (A x) p = q*bracket x w p := by
  have ay : A x = join x w m q := by
    funext i
    have e := congrFun hz i
    simp only [join] at e ⊢
    linear_combination e
  rw [ay]
  simp only [join,bracket]
  ring

theorem local_orders (h : quadratic A) (P : Fin 7 → Triple R)
    (j : Fin 7) (x u : Triple R) (e s q : R)
    (fix : ∀ i, A (P j) i=e*P j i) (hx : x = join (P j) u s q) :
    (∀ i, q^3 ∣ psi A x i) ∧ q^8 ∣ ∏ l, bracket x (A x) (P l) := by
  let w : Triple R := fun i => s*mixed A (P j) u i + q*A u i - s*e*u i
  have hz : join x (A x) (-(s*e)) 1 = join x w 0 q := by
    rw [hx,h (P j) u s q]
    funext i
    simp only [join,trio,w,fix]
    ring
  refine ⟨fun i => ⟨_,shifted_octic h hz i⟩,?_⟩
  have c (l : Fin 7) : q ∣ bracket x (A x) (P l) := ⟨_,shifted_cubic hz _⟩
  have d : q^2 ∣ bracket x (A x) (P j) := by
    refine ⟨bracket u w (P j),?_⟩
    rw [shifted_cubic hz,hx]
    simp only [bracket,join]
    ring
  have low := prod_dvd_prod_of_dvd (s:=univ.erase j)
    (fun _ => q) (fun l => bracket x (A x) (P l)) (fun l _ => c l)
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at low
  have joint := mul_dvd_mul low d
  rw [←pow_add,prod_erase_mul _ _ (mem_univ j)] at joint
  exact joint

#print axioms shifted_octic
#print axioms shifted_cubic
#print axioms local_orders
end ThreeCubesResearch.FX.Geiser
