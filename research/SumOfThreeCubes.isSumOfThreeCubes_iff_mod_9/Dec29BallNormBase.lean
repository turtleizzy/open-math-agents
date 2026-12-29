import Dec29BallNormSpecial
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.CharP.Algebra

/-! Reduction of the finite free integral model of a generic section. -/
namespace ThreeCubesResearch.BallNorm

open Module

variable {O A k : Type*} [CommRing O] [Nontrivial O] [CommRing A]
    [Field k] [CharP k 3] [Algebra O A] [Algebra O (RatFunc k)] [Free O A]

theorem model_degree (t g p : O) (w s h : A) (D : ℕ)
    (ht : algebraMap O (RatFunc k) t=RatFunc.X)
    (hp : algebraMap O (RatFunc k) p=0)
    (hg : algebraMap O (RatFunc k) g=0)
    (hr : w^D=algebraMap O A p*h)
    (hs : let u := algebraMap O A t
          let c := algebraMap O A g
          s^3+c*(w-1-u)^2*s+c^2*(w-1-u)*s^2=(1+u)*(w-1)*(w-u)) :
    3 ∣ finrank O A := by
  let B := TensorProduct O (RatFunc k) A
  let f : A →ₐ[O] B := Algebra.TensorProduct.includeRight
  have he (x : O) : f (algebraMap O A x) =
      algebraMap (RatFunc k) B (algebraMap O (RatFunc k) x) :=
    (f.commutes x).trans (IsScalarTower.algebraMap_apply O (RatFunc k) B x)
  have hd : finrank (RatFunc k) B=finrank O A := finrank_baseChange
  rw [← hd]
  rcases eq_zero_or_pos (finrank (RatFunc k) B) with h0|h0
  · rw [h0]
    exact dvd_zero _
  have : Nontrivial B := Module.nontrivial_of_finrank_pos h0
  have : CharP B 3 := charP_of_injective_algebraMap (algebraMap (RatFunc k) B).injective 3
  have hw : (f w)^D=0 := by rw [← map_pow,hr,map_mul,he,hp,map_zero,zero_mul]
  have e := congrArg f hs
  simp only [map_add,map_mul,map_pow,map_sub,map_one,he,ht,hg,map_zero,
    zero_mul,add_zero,show (0:B)^2=0 by ring] at e
  exact residue_degree (k:=k) (s:=f s) hw e

#print axioms model_degree

end ThreeCubesResearch.BallNorm
