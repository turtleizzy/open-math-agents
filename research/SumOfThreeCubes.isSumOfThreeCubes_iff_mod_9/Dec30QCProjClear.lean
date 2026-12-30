import Dec30QCProjOutput
import Dec30QCProjPrime

/-! Primitivity of the twist removes all denominators, including at a vanishing mark. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n c : ℤ} {q : Eis} {j : Data}

theorem clear_aux {p a : ℤ} {u v : Eis} (hg : IsCoprime q.re q.im)
    (hc : IsCoprime a q.norm) (h : star q*u=(a:Eis)*(star q*v-W*p)) : q.norm ∣ p := by
  apply real_dvd hg hc
  refine ⟨star W*((a:Eis)*v-u),?_⟩
  linear_combination star W*h-(a:Eis)*p*Wnorm

theorem clear (h : Quad n c q j) (hb : q.norm ≠ 0) (hc : c ≠ 0)
    (hg : IsCoprime q.re q.im) (ha : IsCoprime c q.norm) :
    let γ := column n q j
    q.norm ∣ γ.re ∧ q.norm ∣ -(row n j).r ∧ q.norm ∣ γ.im ∧ q.norm ∣ mark n j := by
  have e := eis h
  rw [sc_mul] at e
  let U := mul (n:Eis) (turn j.A) (mul (n:Eis) j.E j.H)
  have x : q.norm ∣ (row n j).r :=
    clear_aux (u:=U.r) (v:=N (n:Eis) j.E) hg ha (congrArg Vec.r e)
  have y : q.norm ∣ (row n j).s :=
    clear_aux (u:=U.s) (v:=0) hg ha (by rw [mul_zero]; exact congrArg Vec.s e)
  have z : q.norm ∣ (column n q j).im := by
    have t := (outputs h hb hc).2.1
    have d : q.norm ∣ c*(-(row n j).r+(column n q j).im) := ⟨_,t.symm⟩
    have u := dvd_add (ha.symm.dvd_of_dvd_mul_left d) x
    simpa using u
  refine ⟨real_dvd (a:=1) hg isCoprime_one_left ?_,dvd_neg.mpr x,z,y⟩
  have dz : star q ∣ ((column n q j).im:Eis) := by
    obtain ⟨r,hr⟩ := z
    rw [hr,Int.cast_mul,NormGrid.norm_eis]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have r (w : Eis) : ((w.re:Eis))=w-W*w.im := by
    rw [eq_sub_iff_add_eq,←beta_eq]
    rfl
  rw [Int.cast_one,one_mul,r]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right dz _)

theorem decode (h : Quad n c q j) (hb : q.norm ≠ 0) (hc : c ≠ 0)
    (hg : IsCoprime q.re q.im) (ha : IsCoprime c q.norm) :
    ∃ x y z d : ℤ, column n q j=(q.norm:Eis)*beta x z ∧
      row n j=sc q.norm (lineVec y d) ∧ N n j.A=c*(y+z) ∧ N n j.D=q.norm^2*(x+z) ∧
      mark n j=q.norm*d ∧ x^3+y^3+z^3=n*d^3 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨d,hd⟩⟩ := clear h hb hc hg ha
  obtain ⟨ht,hu,hv⟩ := outputs h hb hc
  refine ⟨x,y,z,d,?_,?_,mul_left_cancel₀ hb ?_,?_,hd,
    mul_left_cancel₀ (pow_ne_zero 3 hb) ?_⟩
  · apply QuadraticAlgebra.ext <;> simp [beta,hx,hz]
  · apply Vec.ext
    · simpa [sc,lineVec] using congrArg Neg.neg hy
    · exact hd
    · simp [sc,lineVec,ht]
  · rw [hu,hy,hz]
    ring
  · rw [hv,hx,hz]
    ring
  · have eq := cube_scaled h hb hc
    dsimp only at eq
    rw [hx,hy,hz,hd] at eq
    linear_combination eq

#print axioms clear
#print axioms decode

end Proj

end ThreeCubesResearch.QC
