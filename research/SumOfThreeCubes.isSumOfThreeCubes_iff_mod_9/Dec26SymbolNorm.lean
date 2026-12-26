import Dec26SymbolProduct

/-! A Jacobi generator of norm p contributes a trivial product when
the prescribed integer is a cube modulo p. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual EisensteinCube QuadraticAlgebra DyadicNorm CubicJacobi

variable {l : List ℕ}

theorem factor {p : ℕ} (hp : p.Prime) (sp : p%3=1) (h : ∀ q∈l, Inert q)
    (hc : ∃ u : ZMod p, u^3=l.prod) {C : Eis} (hd : (p:ℤ)∣C.norm) :
    ∃ A B : Eis, C=A*B ∧ A.norm=(p:ℤ) ∧ (3:ℤ)∣A.im ∧ Product l A 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have dv : 3∣Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  let P := jacobiSum χ χ
  have hn : P.norm=(p:ℤ) := norm_sum ho
  have he : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have hi : (3:ℤ)∣P.im := im_three he dv
  have ha : Product l P 1 := jacobi_of_cube sp h ho hc
  have prime := prime_of_norm (z:=P) (hn.symm ▸ Nat.prime_iff_prime_int.mp hp)
  have hd' : P ∣ C * star C := by
    rw [← algebraMap_norm_eq_mul_star]
    obtain ⟨a,ha⟩ := hd
    rw [ha, ← hn, map_mul, algebraMap_norm_eq_mul_star]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rcases prime.dvd_or_dvd hd' with ⟨B,hB⟩|⟨B,hB⟩
  · exact ⟨P,B,hB,hn,hi,ha⟩
  · refine ⟨star P,star B,?_,by simpa using hn,?_,by simpa using star_product ha⟩
    · simpa only [star_star,star_mul'] using congrArg star hB
    · simpa using hi

theorem cube_product {C : Eis} (cop : IsCoprime C (star C)) (hn : ¬3∣C.norm)
    (him : 3∣C.im) {w : ℤ} (hc : C.norm=w^3)
    (good : ∀ q∈l, Inert q ∧ ¬(q:ℤ)∣C.norm) : Product l C 1 := by
  have prod : C*star C=(w:Eis)^3 := by
    rw [←algebraMap_norm_eq_mul_star,hc]; simp
  obtain ⟨d,e,he⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have h6 := im_cube d
  have h3 : (3:ℤ)∣(d^3).im := dvd_trans (by decide : (3:ℤ)∣6) h6
  have hn' : ¬(3:ℤ)∣(d^3).norm := by
    intro hh
    apply hn
    rw [←he,map_mul]
    exact dvd_mul_of_dvd_left hh _
  have hu := im_cancel (B:=(e:Eis)) h3 (he.symm ▸ him) hn'
  have hz : (e:Eis).im=0 := by
    have hh := unit_cases e
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hh
    rcases hh with h|h|h|h|h|h <;> rw [h.2] at hu ⊢ <;> norm_num at *
  apply product_one
  intro q hq
  obtain ⟨iq,no⟩ := good q hq
  rw [←he,map_mul] at no
  have h1 : ¬(q:ℤ)∣(d^3).norm := fun h => no (dvd_mul_of_dvd_left h _)
  have h2 : ¬(q:ℤ)∣(e:Eis).norm := fun h => no (dvd_mul_of_dvd_right h _)
  have hh := mul (cube iq h1) (real iq h2 (hz.symm ▸ dvd_zero _))
  rw [he,one_mul] at hh
  exact hh

end ThreeCubesResearch.InertSymbol
