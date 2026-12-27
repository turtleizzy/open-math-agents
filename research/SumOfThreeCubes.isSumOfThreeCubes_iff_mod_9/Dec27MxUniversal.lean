import Dec27MxFamily

/-! Global approximation of the exact matrix equations at an arbitrary modulus. -/
namespace ThreeCubesResearch.GUCone.Approx
open Dec26GCMatrix Matrix

variable {n m D X Y Z : ℤ}

/-- One fixed part of the frame determinant and arbitrarily large inert prime
cofactors. Each such determinant allows an unbounded family of matrices. -/
def Reach (n m D X Y Z : ℤ) : Prop :=
  ∃ b : ℤ, b≠0 ∧ Supported m b ∧
    ∀ B : ℤ, ∃ p : ℤ, Inert p ∧ B < |p| ∧ IsCoprime m p ∧
      Family n m D X Y Z (b*p)

theorem Input.reach (o : Input m n D X Y Z) (hn : n≠0)
    (hm : 1 < m) (h3 : 3∣m) : Reach n m D X Y Z := by
  obtain ⟨A,u,eh,sa,cu⟩ := part m o.nonH
  obtain ⟨b,U,ek,sb,cU⟩ := part m o.nonK
  obtain ⟨c,V,eq,sc,cV⟩ := part m o.nonQ
  have na := left_ne_zero_of_mul (eh ▸ o.nonH : A*u≠0)
  have nb := left_ne_zero_of_mul (ek ▸ o.nonK : b*U≠0)
  have nc := left_ne_zero_of_mul (eq ▸ o.nonQ : c*V≠0)
  have sm : Supported m (A*m) := sa.mul (support_self _)
  have dm : m∣A*m := dvd_mul_left _ _
  have row := o.row
  have ehh := initial_norm X Y Z
  rw [ek,eq] at row
  rw [ek] at ehh
  refine ⟨b,nb,sb,?_⟩
  intro B
  obtain ⟨s⟩ := resolve (mul_ne_zero na (by omega : m≠0)) (h3.trans dm) hn
    (sm o.unitD) nb nc (fun _ h => sb (coprime_factor h dm))
    (fun _ h => sc (coprime_factor h dm)) (sm cU) (sm cV) row ehh B
  exact ⟨s.p,s.prime,s.large,coprime_factor s.away dm,realize hm na sa cu eh o.unitD s⟩

theorem universal (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hm : 1 < m) (h3 : 3∣m) :
    ∃ D X Y Z : ℤ, Input m n D X Y Z ∧ Reach n m D X Y Z := by
  obtain ⟨d,x,y,z,h⟩ := enter hn ha (by omega : 0 < m)
  exact ⟨d,x,y,z,h,h.reach hn hm h3⟩

def AllModuli (n : ℤ) : Prop :=
  ∀ m : ℤ, 0 < m → ∀ B : ℤ,
    ∃ (t : ℤ) (U : Mat), test n t U ∧ m^2∣t ∧ B < |t|

theorem all_moduli (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    AllModuli n := by
  intro m hm B
  obtain ⟨D,X,Y,Z,_,b,_,_,h⟩ := universal hn ha (by omega : 1<3*m) (dvd_mul_right _ _)
  obtain ⟨p,_,_,_,f⟩ := h B
  obtain ⟨t,U,hu,_,_,ht,hl⟩ := f B
  exact ⟨t,U,hu,(pow_dvd_pow_of_dvd (dvd_mul_left m 3) 2).trans ht,hl⟩

#print axioms Input.reach
#print axioms universal
#print axioms all_moduli
end ThreeCubesResearch.GUCone.Approx
