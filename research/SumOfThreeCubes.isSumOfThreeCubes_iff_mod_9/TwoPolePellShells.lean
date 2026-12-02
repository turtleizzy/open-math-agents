import ProjectiveResultant

/-! The numerator of one coordinate and the common denominator of a two-pole
parametrization bound all its integral parameter pairs by a single resultant.
The bound holds at arbitrary homogeneous degree. -/
namespace ThreeCubesResearch.TwoPolePellShells

open Polynomial

noncomputable def value (d : ℕ) (f : ℤ[X]) (u v : ℤ) :=
  MvPolynomial.eval ![u,v] (f.homogenize d)

private theorem bezout (d : ℕ) (f g T : ℤ[X]) (hf : f.natDegree ≤ d+1)
    (hg : g.natDegree ≤ d+1) (hT : T.degree < ↑((d+1)+(d+1))) :
    ∃ A B : ℤ[X], A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      f*A+g*B=C (resultant f g (d+1) (d+1))*T := by
  let T' : degreeLT ℤ ((d+1)+(d+1)) := ⟨T,mem_degreeLT.mpr hT⟩
  let Z := adjSylvester (m:=d+1) (n:=d+1) f g T'
  have h : (sylvesterMap f g hf hg Z).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester f g hf hg) T').1)
  have deg (a : degreeLT ℤ (d+1)) : (a.1 : ℤ[X]).natDegree ≤ d := by
    have e := mem_degreeLT.mp a.2
    by_cases hz : (a.1 : ℤ[X]) = 0
    · simp [hz]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).2 e)
  exact ⟨Z.2,Z.1,deg Z.2,deg Z.1,by simpa [Algebra.smul_def,Z,T',sylvesterMap,add_comm] using h⟩

/-- A primitive integral specialization forces the entire denominator value
to divide the resultant, including all its prime powers. -/
theorem common_content {d : ℕ} (f g : ℤ[X]) (hf : f.natDegree = d+1)
    (hg : g.natDegree ≤ d+1)
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    {u v k : ℤ} (huv : IsCoprime u v)
    (hfdiv : k ∣ value (d+1) f u v) (hgdiv : k ∣ value (d+1) g u v) :
    resultant f g (d+1) (d+1) ≠ 0 ∧ k ∣ resultant f g (d+1) (d+1) := by
  let R := resultant f g (d+1) (d+1)
  have hn : resultant f g ≠ 0 := by
    have h := resultant_ne_zero _ _ hc
    change resultant _ _ (f.map _).natDegree (g.map _).natDegree ≠ 0 at h
    rw [natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_map_eq_of_injective Int.cast_injective,resultant_map_map] at h
    exact fun e => h (by rw [e,map_zero])
  have hR : R ≠ 0 := by
    have h := resultant_add_right_deg f g (d+1) g.natDegree ((d+1)-g.natDegree) le_rfl
    rw [Nat.add_sub_of_le hg,← hf,← leadingCoeff] at h
    dsimp [R]
    rw [← hf,h]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr
      (fun e => by simp [e] at hf))) hn
  refine ⟨hR,?_⟩
  let ev := MvPolynomial.eval ![u,v]
  have dvd (T : ℤ[X]) (hT : T.degree < ↑((d+1)+(d+1))) :
      k ∣ ev ((C R*T).homogenize ((d+1)+d)) := by
    obtain ⟨A,B,hA,hB,he⟩ := bezout d f g T hf.le hg hT
    change f*A+g*B=C R*T at he
    rw [← he,homogenize_add,homogenize_mul _ _ hf.le hA,homogenize_mul _ _ hg hB,
      map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left hfdiv _) (dvd_mul_of_dvd_left hgdiv _)
  let j := (d+1)+d
  have hj : j < (d+1)+(d+1) := by dsimp [j]; omega
  have hx : k ∣ R*u^j := by
    have hd := dvd (X^j) (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hj)
    rw [homogenize_C_mul,homogenize_X_pow (le_refl j)] at hd
    simpa [ev] using hd
  have hy : k ∣ R*v^j := by
    have hd := dvd 1 (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr (show (0:ℕ)<(d+1)+(d+1) by omega))
    rw [mul_one,homogenize_C] at hd
    simpa [ev,j] using hd
  obtain ⟨a,b,e⟩ := huv.pow_left (m:=j) |>.pow_right (n:=j)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨a*x+b*y,by linear_combination a*hx+b*hy-R*e⟩

theorem integral_parameter {d : ℕ} (f g : ℤ[X]) (hf : f.natDegree = d+1)
    (hg : g.natDegree ≤ d+1)
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    {u v : ℤ} (huv : IsCoprime u v)
    (hint : value (d+1) f u v ∣ value (d+1) g u v) :
    resultant f g (d+1) (d+1) ≠ 0 ∧ value (d+1) f u v ∣ resultant f g (d+1) (d+1) :=
  common_content f g hf hg hc huv (dvd_refl _) hint

/-- If a squarefree integer times the bounded projective content is a fixed
integer times a cube, the squarefree integer itself divides a fixed integer. -/
theorem squarefree_denominator {D H Q c R : ℤ} (sd : Squarefree D) (hc : c ∣ R)
    (eqn : c*D=H*Q^3) : D ∣ H*R^3 := by
  have qq : Q*Q ∣ c*D := ⟨H*Q,by rw [eqn]; ring⟩
  have qr : Q ∣ c := sd.dvd_of_squarefree_of_mul_dvd_mul_left qq
  have base : D ∣ H*Q^3 := ⟨c,by rw [←eqn]; ring⟩
  exact base.trans (mul_dvd_mul_left H (pow_dvd_pow_of_dvd (qr.trans hc) 3))

#print axioms squarefree_denominator
#print axioms common_content
#print axioms integral_parameter
end ThreeCubesResearch.TwoPolePellShells
