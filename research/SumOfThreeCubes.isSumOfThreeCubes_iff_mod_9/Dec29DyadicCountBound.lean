import Dec29DyadicCountPacked

/-! A uniform bound for the number of small representatives in any interval of b² dyadic indices. -/
namespace ThreeCubesResearch.DyadicCount

open Stride Block
open QuadLift (Box)
open Finset

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec} {p h r H K J : ℕ} {u : Fin 3} {S : Finset ℕ}

theorem Row.late (f : Row n T) (l : Limit n D A T)
    (nc : coeff A u≠0) (hp : p.Prime) (o : Odd p)
    (rh : r≤h) (pa : ¬(p:ℤ)^r∣A u-D*T (p^r) u)
    (pos : 0< H) (a : Box H A) (d : |D|≤ H) (k : 0< K)
    (late : ∀ i ∈ S, 18*H^3*p^h*K≤ i)
    (g : ∀ i ∈ S, J≤ i ∧ i< J+(p^h)^2 ∧ Small T (p^h) K i) :
    S.card ≤ (factor p r (coeff A u)+1)*(p^h*((2*(2*H*K)+1)*(2*(2*H*K)+1))) := by
  have dp := pow_pos hp.pos h
  obtain ⟨v,an⟩ : ∃ v, A v≠0 := by
    by_contra! z
    exact nc (by simp [coeff,cube,z])
  obtain ⟨W,w⟩ := f.displacement l dp
  have fit (i : ℕ) (v : i ∈ S) := (g i v).2.2.fit f l dp k pos a d (w i)
  have plane (i : ℕ) (v : i ∈ S) := (fit i v).2 (late i v)
  apply packed (J:=J) dp an (fun i v => ⟨(g i v).1,(g i v).2.1⟩)
    (fun i v => (fit i v).1) plane (fun i j => f.same dp o.pow w)
  exact fun i v j _ => f.separate l nc hp o rh pa w (plane i v)

def cost (F H : ℕ) := 18*H^3+(F+1)*(4*H+1)^2

theorem Row.count (f : Row n T) (l : Limit n D A T)
    (nc : coeff A u≠0) (hp : p.Prime) (o : Odd p)
    (rh : r≤h) (pa : ¬(p:ℤ)^r∣A u-D*T (p^r) u)
    (pos : 0< H) (a : Box H A) (d : |D|≤ H) (k : 0< K)
    (g : ∀ i ∈ S, J≤ i ∧ i< J+(p^h)^2 ∧ Small T (p^h) K i) :
    S.card ≤ cost (factor p r (coeff A u)) H*p^h*K^2 := by
  let m := 18*H^3*p^h*K
  let R := S.filter (fun i => m≤ i)
  have b : S⊆range m ∪ R := by
    intro i v
    simp only [R,mem_union,mem_range,mem_filter]
    exact or_iff_not_imp_left.mpr (fun b => ⟨v,by omega⟩)
  have e := f.late (h:=h) (J:=J) (S:=R) l nc hp o rh pa pos a d k
    (fun _ v => (mem_filter.mp v).2) (fun _ v => g _ (mem_filter.mp v).1)
  have w : 2*(2*H*K)+1≤(4*H+1)*K := by rw [add_mul,one_mul];linarith
  have z := Nat.mul_le_mul w w
  refine (card_le_card b).trans ((card_union_le _ _).trans ?_)
  rw [card_range]
  refine (Nat.add_le_add (le_mul_of_one_le_right (Nat.zero_le m) k)
    (e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)))).trans_eq ?_
  unfold m cost
  ring

#print axioms Row.late
#print axioms Row.count

end ThreeCubesResearch.DyadicCount
