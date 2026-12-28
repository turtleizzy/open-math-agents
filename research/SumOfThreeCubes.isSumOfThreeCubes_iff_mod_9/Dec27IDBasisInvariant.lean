import Dec27IDBasisClear
import Dec27IDBasisThree

/-! The index-form reduction detects the prime three in the trace denominator.
This condition is unchanged if the basis elements are translated by integers. -/

namespace ThreeCubesResearch.ID.Basis.Table

theorem three_den {t : Table} {s k : ℤ} {A B : ℚ} (ht : t.Good s k)
    (hr : t.Regular) (hc : t.Chart A B)
    (hs : (s:ZMod 3)=0) (hk : (k:ZMod 3)≠0) :
    (¬ (3:ℤ) ∣ (A.den.lcm B.den : ℕ)) ↔ t.LocalThree := by
  have hk' : ¬ (3:ℤ) ∣ k := by
    rintro ⟨u,rfl⟩
    apply hk
    push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul]
  rw [supports ht hr hc (by norm_num : Prime (3:ℤ)) hk',←test_three ht hs hk]
  simp only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

theorem translated {t v : Table} {s k s' k' : ℤ} {A B : ℚ}
    (ht : t.Good s k) (hv : v.Good s' k') (hr : t.Regular) (hc : t.Chart A B)
    (hs : (s:ZMod 3)=0) (hk : (k:ZMod 3)≠0)
    (hs' : (s':ZMod 3)=0) (hk' : (k':ZMod 3)≠0)
    (ha : t.a=v.a) (hd : t.d=v.d) (hp : t.p=v.p) (hq : t.q=v.q)
    (hb : ((v.b*v.c:ℤ):ZMod 3)=0) :
    (3:ℤ) ∣ (A.den.lcm B.den : ℕ) := by
  by_contra hh
  have h := (three_den ht hr hc hs hk).mp hh
  have h' : v.LocalThree := by
    unfold LocalThree disc at h ⊢
    rwa [ha,hd,hp,hq] at h
  exact (test_three hv hs' hk').mpr h' hb

theorem level_three (s k : ℤ) (h : (3:ℤ) ∣ s^3-3*k)
    (hn : ¬ (9:ℤ) ∣ s^3-3*k) : (s:ZMod 3)=0 ∧ (k:ZMod 3)≠0 := by
  have hd : (3:ℤ) ∣ s^3 := (dvd_sub_left (dvd_mul_right _ _)).mp h
  have h3 := (by norm_num : Prime (3:ℤ)).dvd_of_dvd_pow hd
  obtain ⟨u,rfl⟩ := h3
  constructor
  · push_cast
    rw [show (3:ZMod 3)=0 by decide,zero_mul]
  intro he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨v,rfl⟩ := he
  exact hn ⟨3*u^3-v,by push_cast;ring⟩

#print axioms three_den
#print axioms translated
#print axioms level_three
end ThreeCubesResearch.ID.Basis.Table
