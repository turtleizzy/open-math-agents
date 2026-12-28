import Dec27GEOrbitPair
import Dec27GEOrbitCRT

/-! At coefficient one the reciprocal orbit still supplies primitive
Hesse rows. We only require a congruence at three. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit.Sharp

variable {n H e u p : ℤ}

private theorem divide (he : e=1 ∨ e= -1) (hn : ¬ n*e ≡ 1 [ZMOD 3])
    (hp : p ≡ e [ZMOD 3]) (hu : u ≡ n-1*e [ZMOD 3])
    (dv : u*p∣u^3+1*p^3-n) :
    ∃ Y : ℤ, n=u^3+p^3+3*u*p*Y := by
  obtain ⟨v,hv⟩ := dv
  have t : (n:ZMod 3)*e≠1 := by
    intro eq
    rw [←Int.cast_mul,←Int.cast_one (R:=ZMod 3),ZMod.intCast_eq_intCast_iff] at eq
    exact hn eq
  have ne : (e:ZMod 3)≠0 := by rcases he with rfl|rfl <;> simp
  have b : (p:ZMod 3)=e := (ZMod.intCast_eq_intCast_iff ..).mpr hp
  have c : (u:ZMod 3)=((n-1*e:ℤ):ZMod 3) := (ZMod.intCast_eq_intCast_iff ..).mpr hu
  have eq := congrArg (fun z : ℤ => (z:ZMod 3)) hv
  push_cast at c eq
  rw [b,c] at eq
  have test : ∀ N E V : ZMod 3, N*E≠1 → E≠0 →
      (N-1*E)^3+1*E^3-N=(N-1*E)*E*V → V=0 := by decide
  have rv := test _ _ _ t ne eq
  obtain ⟨Z,hZ⟩ : (3:ℤ)∣v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp rv
  exact ⟨-Z,by linear_combination -hv-u*p*hZ⟩

theorem seed (hn : 3≤n) (hh : 0≤H) :
    ∃ (r : State ℤ) (u p Y : ℤ),
      n=u^3+p^3+3*u*p*Y ∧ Pair n 1 r.x r.y r.l p u ∧
      r.x<0 ∧ H< |r.x| ∧ |r.y|≤|r.x| := by
  obtain ⟨e,he,hne⟩ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ ¬ n*e ≡ 1 [ZMOD 3] := by
    by_cases h : n%3=1
    · exact ⟨-1,Or.inr rfl,by rw [mul_neg_one]; unfold Int.ModEq; omega⟩
    · exact ⟨1,Or.inl rfl,by rw [mul_one]; unfold Int.ModEq;omega⟩
  let w := e*(n^2-1)
  have n2 : 0<n^2-1 := by nlinarith
  have wp : |w|=n^2-1 := by
    rcases he with rfl|rfl <;> simp only [w,one_mul,neg_mul,abs_neg,abs_of_pos n2]
  have hw : w≠0 := abs_pos.mp (by omega)
  have ew : e*w=n^2-1 := by rcases he with rfl|rfl <;> simp [w]
  have big : 3*|w|+2<1*n^3 := by
    rw [wp]
    nlinarith only [mul_nonneg (show 0≤n-3 by omega) (sq_nonneg n)]
  have hb : 4≤1*n^3 := by omega
  obtain ⟨K,hk,kn,_,cover⟩ := trim (P:=3) (by decide) n
  have ck : IsCoprime (K:ℤ) (n^2*(1*n^3)) := by
    rw [one_mul]
    exact kn.pow_right.mul_right kn.pow_right
  have wn : IsCoprime w n := ⟨-e,n,by linear_combination -ew⟩
  have cw : IsCoprime w (n^2*(1*n^3)) := by
    rw [one_mul]
    exact wn.pow_right.mul_right wn.pow_right
  have nn : (n.natAbs:ℤ)=n := by rw [Int.natCast_natAbs,abs_of_pos (by omega)]
  have hl : 0<n.natAbs := Int.natAbs_pos.mpr (by omega)
  have dz : (n.natAbs:ℤ)∣n^2*(1*n^3) := ⟨n^4,by rw [nn];ring⟩
  have uz : IsCoprime w (n.natAbs:ℤ) := by rw [nn];exact wn
  obtain ⟨r,p,u,t⟩ := anchored (by omega : 1<n) hb big he hw ew hk hl ck cw dz uz hh
  have m : p ≡ e [ZMOD 3] ∧ u ≡ n-1*e [ZMOD 3] := by
    by_cases d : (3:ℤ)∣n
    · rw [←nn] at d
      exact ⟨t.pL.of_dvd d,t.uL.of_dvd d⟩
    have dk : (3:ℤ)∣K := by
      have h : 3∣K := dvd_trans (by decide : 3∣3^4) (cover 3 Nat.prime_three dvd_rfl d)
      exact_mod_cast h
    exact ⟨t.pK.of_dvd dk,t.uK.of_dvd dk⟩
  obtain ⟨Y,hy⟩ := divide he hne m.1 m.2 t.pair.dvd
  exact ⟨r,u,p,Y,hy,t.pair,t.neg,t.tall,t.order⟩

#print axioms seed
end ThreeCubesResearch.GURec.State.Shift.Orbit.Sharp
