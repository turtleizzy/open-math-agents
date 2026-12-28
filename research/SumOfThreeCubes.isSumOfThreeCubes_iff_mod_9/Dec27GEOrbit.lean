import Dec27GEOrbitRows

/-! Fixed-sum simultaneous integer congruences, and the exact remaining square. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit
open GUShanks

variable {n x u p a e H Z : ℤ} {M : ℕ}

theorem congruences (m : ℕ) (hm : 0 < m)
    (sol : ∀ (q : ℕ) [Fact q.Prime], q∣m →
      ∃ y z : ℤ_[q], y+z=(p:ℤ_[q]) ∧ (x:ℤ_[q])^3+y^3+z^3=(n:ℤ_[q])) :
    ∃ y : ℤ, x^3+y^3+(p-y)^3 ≡ n [ZMOD (m:ℤ)] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,by unfold Int.ModEq;simp⟩
  | prime_pow q k hq hk =>
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨y,z,h,g⟩ := sol q (dvd_pow_self _ hk.ne')
    rw [show z=(p:ℤ_[q])-y by rw [←h];ring] at g
    let f : ℤ_[q] →+* ZMod (q^k) := PadicInt.toZModPow k
    refine ⟨(f y).val,?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using congrArg f g
  | coprime a b ha hb ab ih ij =>
    obtain ⟨y,e⟩ := ih (by omega) (fun q _ d => sol q (dvd_mul_of_dvd_left d b))
    obtain ⟨z,g⟩ := ij (by omega) (fun q _ d => sol q (dvd_mul_of_dvd_right d a))
    have cp : IsCoprime (a:ℤ) b := by simpa [Int.isCoprime_iff_nat_coprime] using ab
    obtain ⟨r,r₁,r₂⟩ := simultaneous cp y z
    refine ⟨r,?_⟩
    rw [Nat.cast_mul]
    have mv : ∀ {l t : ℤ}, r ≡ t [ZMOD l] →
        x^3+r^3+(p-r)^3 ≡ x^3+t^3+(p-t)^3 [ZMOD l] :=
      fun h => ((h.pow 3).add_left _).add ((h.sub_left _).pow 3)
    exact combine cp ((mv r₁).trans e) ((mv r₂).trans g)

theorem supply (hn : 1< |n|) (h4 : n%9≠4) (h5 : n%9≠5) (hm : 0<M) :
    ∃ a e : ℤ, 4≤a ∧ (e=1 ∨ e= -1) ∧ ∀ H : ℤ, ∃ u p Z D : ℤ,
      H< |p| ∧ H*p^2< |u| ∧ u*p<0 ∧ IsCoprime u p ∧ Aligned n M a e p u ∧
      n=u^3+(a^3+1)*p^3-3*u*p*Z ∧ D=p^2-4*u*(a*u+a^2*p+Z) ∧ 0<D ∧
      3*p*D=4*n-4*(u+a*p)^3-p^3 ∧
      (∀ (q : ℕ) [Fact q.Prime], (q∣weight n M ∨ (q:ℤ)∣u) →
        IsSquare (D:ℤ_[q]) ∧
        ∃ y z : ℤ_[q], y+z=(p:ℤ_[q]) ∧ ((u+a*p:ℤ):ℤ_[q])^3+y^3+z^3=(n:ℤ_[q])) ∧
      (∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q∣m → q∣weight n M ∨ (q:ℤ)∣u) →
        ∃ y : ℤ, (u+a*p)^3+y^3+(p-y)^3 ≡ n [ZMOD (m:ℤ)]) ∧
      (∃ y z : ℝ, y+z=(p:ℝ) ∧ ((u+a*p:ℤ):ℝ)^3+y^3+z^3=(n:ℝ)) ∧
      (IsSquare D ↔ ∃ y z : ℤ, y+z=p ∧ (u+a*p)^3+y^3+z^3=n) := by
  obtain ⟨a,e,ha,he,t⟩ := rows hn h4 h5 hm
  refine ⟨a,e,ha,he,?_⟩
  intro H
  obtain ⟨u,p,Z,r⟩ := t H
  let D := p^2-4*u*(a*u+a^2*p+Z)
  let x := u+a*p
  have hp : p≠0 := right_ne_zero_of_mul r.sign.ne
  have h : 3*p*D=4*n-4*x^3-p^3 := by
    unfold x D
    linear_combination -4*r.level
  have d : 4∣p^2-D := ⟨u*(a*u+a^2*p+Z),by unfold D;ring⟩
  have loc : ∀ (q : ℕ) [Fact q.Prime], (q∣weight n M ∨ (q:ℤ)∣u) →
      ∃ y z : ℤ_[q], y+z=(p:ℤ_[q]) ∧ (x:ℤ_[q])^3+y^3+z^3=(n:ℤ_[q]) :=
    fun q _ b => (lift hp h d (padic_parity q)).mp (r.square q b)
  have re : ∀ z : ℝ, 2∣z^2 → 2∣z := fun z _ => ⟨z/2,by ring⟩
  have pd : (0:ℝ)≤D := by exact_mod_cast (show 0≤D from r.positive.le)
  have sr : IsSquare (D:ℝ) := (isSquare_iff_exists_sq _).mpr ⟨Real.sqrt D,(Real.sq_sqrt pd).symm⟩
  exact ⟨u,p,Z,D,r.large,r.spread,r.sign,r.cop,r.marks,r.level,rfl,r.positive,h,
    fun q _ b => ⟨r.square q b,loc q b⟩,
    fun m hm b => congruences m hm (fun q _ c => loc q (b q Fact.out c)),
    (lift hp h d re).mp sr,
    exact_pair hp h d (fun _ e => Int.prime_two.dvd_of_dvd_pow e)⟩

#print axioms congruences
#print axioms supply
end ThreeCubesResearch.GURec.State.Shift.Orbit
