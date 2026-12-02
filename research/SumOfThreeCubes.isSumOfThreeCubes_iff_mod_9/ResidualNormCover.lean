import TwoPrimeConcentration
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Removing one split prime from a primitive Eisenstein norm. The remaining
factor is an Eisenstein cube times one of the six units. Its residues modulo
six give an exact obstruction on the prime generator. -/

namespace ThreeCubesResearch.ResidualNormCover
open EisensteinResidual EisensteinCube QuadraticAlgebra

theorem prime_norm {d : Eis} {p : ℕ} (pp : p.Prime) (hd : d.norm=p) : Prime d := by
  have ip := (Nat.prime_iff_prime_int.mp pp).irreducible
  apply Irreducible.prime
  refine ⟨fun u => ip.not_isUnit (hd ▸ isUnit_iff_norm_isUnit.mp u),?_⟩
  intro A B he
  have H : (p:ℤ)=A.norm*B.norm := by rw [←hd,he,map_mul]
  rcases ip.isUnit_or_isUnit H with h|h
  · exact Or.inl (isUnit_iff_norm_isUnit.mpr h)
  · exact Or.inr (isUnit_iff_norm_isUnit.mpr h)

private theorem remove_prime {d A : Eis} {p : ℕ} (pp : p.Prime) (hd : d.norm=p)
    {w : ℤ} (norm : A.norm=(p:ℤ)*w^3) (cop : IsCoprime A (star A)) (dv : d∣A) :
    ∃ t : Eis, ∃ u : Eisˣ, A=d*(u:Eis)*t^3 := by
  obtain ⟨B,hB⟩ := dv
  have co := cop.of_isCoprime_of_dvd_left (show B∣A from ⟨d,by rw [hB];ring⟩)
  have co' := co.of_isCoprime_of_dvd_right (show star B∣star A from ⟨star d,by rw [hB,star_mul]⟩)
  have nB : B.norm=w^3 := by
    apply mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast pp.ne_zero)
    rw [hB,map_mul,hd] at norm;exact norm
  have E : B*star B=(w:Eis)^3 := by rw [←algebraMap_norm_eq_mul_star,nB];simp
  obtain ⟨t,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' co' E
  exact ⟨t,u,by rw [hB,←hu];ring⟩

theorem alternatives {d A : Eis} {p : ℕ} (pp : p.Prime) (hd : d.norm=p)
    {w : ℤ} (norm : A.norm=(p:ℤ)*w^3) (cop : IsCoprime A (star A)) :
    ∃ D t : Eis, ∃ u : Eisˣ, (D=d ∨ D=star d) ∧ A=D*(u:Eis)*t^3 := by
  have cast : d*star d=(p:Eis) := by rw [←algebraMap_norm_eq_mul_star,hd];simp
  have prod : A*star A=(p:Eis)*(w:Eis)^3 := by rw [←algebraMap_norm_eq_mul_star,norm];simp
  have dvd : d∣A*star A := ⟨star d*(w:Eis)^3,by rw [←mul_assoc,cast,prod]⟩
  rcases (prime_norm pp hd).dvd_mul.mp dvd with h|h
  · obtain ⟨t,u,U⟩ := remove_prime pp hd norm cop h
    exact ⟨d,t,u,Or.inl rfl,U⟩
  · obtain ⟨q,hq⟩ := h
    have h' : star d∣A := ⟨star q,by simpa [mul_comm] using congrArg star hq⟩
    obtain ⟨t,u,U⟩ := remove_prime pp (d:=star d) (by simpa using hd) norm cop h'
    exact ⟨star d,t,u,Or.inr rfl,U⟩

abbrev E6 := QuadraticAlgebra (ZMod 6) (-1) (-1)

def red : Eis →+* E6 where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [re_mul,im_mul]

def choices : List E6 := [⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩,⟨1,1⟩,⟨-1,-1⟩]

private theorem unit_mem (u : Eisˣ) : red (u:Eis)∈choices := by
  have H := unit_cases u
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at H
  rcases H with h|h|h|h|h|h <;> obtain ⟨a,b⟩ := h <;>
    simp [choices,red,a,b]


/-- For every reduced unit and cube the two possible diagonal residue classes
of an odd primitive pair with equal 3-unit residues are excluded. -/
def Excludes (D : E6) : Prop := ∀ r s : ZMod 6, choices.all (fun u =>
    decide (D*u*(⟨r,s⟩:E6)^3≠⟨1,1⟩ ∧ D*u*(⟨r,s⟩:E6)^3≠⟨5,5⟩))=true

theorem one_three : Excludes ⟨1,3⟩ := by unfold Excludes; decide +kernel
theorem four_three : Excludes ⟨4,3⟩ := by unfold Excludes; decide +kernel

theorem exclude_norm {p : ℕ} (pp : p.Prime) {d : Eis} (hd : d.norm=p)
    (first : Excludes (red d)) (second : Excludes (red (star d)))
    {a b w : ℤ} (cop : IsCoprime a b) (n3 : IsCoprime 3 (a^2-a*b+b^2))
    (au : ¬3∣a) (ab3 : a≡b [ZMOD 3]) (ao : ¬2∣a) (bo : ¬2∣b) :
    a^2-a*b+b^2≠(p:ℤ)*w^3 := by
  intro eq
  let A : Eis := ⟨a,b⟩
  obtain ⟨D,t,u,how,form⟩ := alternatives pp hd (A:=A) (by simpa [A,norm_formula] using eq)
    (conjugates_coprime cop n3)
  have H : Excludes (red D) := by rcases how with rfl|rfl <;> assumption
  have test := of_decide_eq_true (List.all_eq_true.mp (H (red t).re (red t).im) _ (unit_mem u))
  have E : red A = red D*red (u:Eis)*(red t)^3 := by simp [form]
  change red D*red (u:Eis)*(red t)^3≠⟨1,1⟩ ∧ red D*red (u:Eis)*(red t)^3≠⟨5,5⟩ at test
  rw [←E] at test
  have cond : a%3=b%3 := ab3
  have residues : (a%6=1 ∧ b%6=1) ∨ (a%6=5 ∧ b%6=5) := by
    rw [Int.dvd_iff_emod_eq_zero] at au ao bo
    have a2 := Int.emod_emod_of_dvd a (by decide : (2:ℤ)∣6)
    have b2 := Int.emod_emod_of_dvd b (by decide : (2:ℤ)∣6)
    have a3 := Int.emod_emod_of_dvd a (by decide : (3:ℤ)∣6)
    have b3 := Int.emod_emod_of_dvd b (by decide : (3:ℤ)∣6)
    have ar := Int.emod_nonneg a (by decide : (6:ℤ)≠0)
    have br := Int.emod_nonneg b (by decide : (6:ℤ)≠0)
    have ar' := Int.emod_lt_of_pos a (by decide : (0:ℤ)<6)
    have br' := Int.emod_lt_of_pos b (by decide : (0:ℤ)<6)
    generalize ar0 : a%6=i at *
    generalize br0 : b%6=j at *
    interval_cases i <;> interval_cases j <;> omega
  rcases residues with h|h
  · apply test.1
    ext
    · exact (ZMod.intCast_eq_intCast_iff a 1 6).2 h.1
    · exact (ZMod.intCast_eq_intCast_iff b 1 6).2 h.2
  · apply test.2
    ext
    · exact (ZMod.intCast_eq_intCast_iff a 5 6).2 h.1
    · exact (ZMod.intCast_eq_intCast_iff b 5 6).2 h.2

end ThreeCubesResearch.ResidualNormCover
