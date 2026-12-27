import Dec27StepSlices

/-! Upper bound for the incidence sum over the two nontrivial characters. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

variable {p m : ℕ} [Fact p.Prime]

theorem third {x : ZMod p} (hm : p=3*m+1) (hx : x≠0) : (x^m)^3=1 := by
  rw [←pow_mul,show m*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one hx]

private theorem split {x u : ZMod p} (hx : x^3=1) (hu : u^3=1)
    (ex : x≠1) (eu : u≠1) : x=u ∨ x=u^2 := by
  have c {t : ZMod p} (ht : t^3=1) (et : t≠1) : t^2+t+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr et)
    linear_combination ht
  have e : (x-u)*(x-u^2)=0 := by
    linear_combination c hx ex - x*c hu eu + hu
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

theorem bad_bound (f : (ZMod p)[X]) (a : ZMod p) (hm : p=3*m+1)
    (hp : 3000012<p) (hf : f≠0) (he : f.natDegree≤6)
    (ha : ¬3∣rootMultiplicity a f) (S : Finset (ZMod p)) (hs : ∀ x∈S, f.eval x≠0) :
    600*(∑ x∈S, hit (f.eval x^m)) ≤ 2*(1000000+204*p) := by
  let T := S.filter fun x => f.eval x^m≠1
  have ht : T.card=∑ x∈S, hit (f.eval x^m) := Finset.card_filter _ _
  rw [←ht]
  by_cases hn : T.Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨ys,ey⟩ := Finset.mem_filter.mp hy
    let u := f.eval y^m
    let B := fun b : ZMod p => Finset.univ.filter fun x => f.eval x^m=b
    have nu : u≠0 := pow_ne_zero _ (hs y ys)
    have su : T ⊆ B u ∪ B (u^2) := by
      intro x hx
      obtain ⟨xs,ex⟩ := Finset.mem_filter.mp hx
      simpa only [B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
        using split (third hm (hs x xs)) (third hm (hs y ys)) ex ey
    have h := (Finset.card_le_card su).trans (Finset.card_union_le (B u) (B (u^2)))
    have h1 : 600*(B u).card ≤ _ := fiber_bound f a u hm hp hf he ha nu
    have h2 : 600*(B (u^2)).card ≤ _ := fiber_bound f a _ hm hp hf he ha (pow_ne_zero 2 nu)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.mul_zero]
    exact Nat.zero_le _

#print axioms bad_bound
end
end ThreeCubesResearch.CubicStep
