import DyadicLift
import PolygonalFinite

namespace PracticalHeptagonal
open PolygonalLift

def heptagonal (k : ℕ) := k*(5*k-3)/2

private theorem hept_cast (v : ℕ) : (heptagonal (2*v) : ℤ) = F 10 3 v := by
  have h : heptagonal (2*v) = v*(10*v-3) := by unfold heptagonal; rw [show 5*(2*v)=10*v by ring, mul_assoc]; omega
  rw [h]
  by_cases hz : v=0
  · simp [hz,F]
  · push_cast [Nat.cast_sub (by omega : 3≤10*v)]; unfold F; ring

/-- A modified odd linear coefficient makes the two slope identities exact over ℤ. -/
private theorem high_shell {a n : ℕ} (ha : 14≤a) :
    ∃ k l : ℕ, heptagonal k + heptagonal l ≡ n [MOD 2^a] ∧
      2*(heptagonal k+heptagonal l) < (2^a)^2 := by
  obtain ⟨e,g,h,H,hh,hH,hdiv,hprod,hg⟩ := dyadic_scales a (by omega)
  have hmin : 128 ≤ H := by
    rw [hH]; exact pow_le_pow_right₀ (by decide : 1≤(2:ℤ)) (by omega : 7≤g)
  obtain ⟨u, _, _, hu⟩ := quadratic_surjective 0 (-5) (by decide) (by decide) a 3
  have hmod : 5*u ≡ 3 [ZMOD (2:ℤ)^a] := by simpa [F] using hu
  have htwo : (2:ℤ) ∣ 2^a := dvd_pow_self _ (by omega)
  have hodd : Odd u := by
    have ht := hmod.of_dvd htwo
    change (5*u)%2=3%2 at ht
    exact ⟨u/2,by omega⟩
  have helper (c d C E : ℤ) (hc : 7<c) (hsmall : 7*c≤H) (hC : Odd C)
      (hder : 2*10*d=5*u*(c-1))
      (identity : ∀ v, F 10 (5*u) (c*v-d)+F 10 (5*u) v = 2*C*F 10 (5*u) v+E)
      (hpar : Even ((n:ℤ)-E)) :
      ∃ k l : ℤ, 0≤k ∧ 0≤l ∧ 7*k<2^a ∧ 7*l<2^a ∧
        F 10 (5*u) k + F 10 (5*u) l ≡ n [ZMOD 2^a] := by
    rw [←hprod]
    exact two_slopes 10 (5*u) c d C E h H 7 n e g (by decide)
      ((by decide : Odd (5:ℤ)).mul hodd) hC hh hH hdiv (by decide) hder identity hpar
      (positive_digits c H 7 (by decide) hc hsmall)
  have hall : ∃ k l : ℤ, 0≤k ∧ 0≤l ∧ 7*k<2^a ∧ 7*l<2^a ∧
        F 10 (5*u) k + F 10 (5*u) l ≡ n [ZMOD 2^a] := by
    rcases Int.even_or_odd' (n:ℤ) with ⟨w,hw|hw⟩
    · exact helper 9 (2*u) 41 (50*u^2) (by decide) (by omega) (by decide) (by ring)
        (fun v => by unfold F; ring) ⟨w-25*u^2,by omega⟩
    · obtain ⟨s,hs⟩ := hodd
      exact helper 13 (3*u) 85 (105*u^2) (by decide) (by omega) (by decide) (by ring)
        (fun v => by unfold F; ring) ⟨w-210*s^2-210*s-52,by rw [hs,hw]; ring⟩
  obtain ⟨k,l,hk,hl,hks,hls,hr⟩ := hall
  have transF (x : ℤ) : F 10 3 x ≡ F 10 (5*u) x [ZMOD (2:ℤ)^a] :=
    (Int.ModEq.refl _).sub (hmod.symm.mul_right x)
  have hf := ((transF k).add (transF l)).trans hr
  lift k to ℕ using hk
  lift l to ℕ using hl
  refine ⟨2*k,2*l,Int.natCast_modEq_iff.mp ?_,?_⟩
  · push_cast; simpa only [hept_cast] using hf
  · have hk' : 7*k < (2:ℕ)^a := by exact_mod_cast hks
    have hl' : 7*l < (2:ℕ)^a := by exact_mod_cast hls
    have hupp (v : ℕ) : heptagonal (2*v) ≤ 10*v^2 := by
      unfold heptagonal
      have hh := Nat.mul_le_mul_left (2*v) (Nat.sub_le (5*(2*v)) 3)
      have hr : 2*v*(5*(2*v)) = 2*(10*v^2) := by ring
      omega
    nlinarith only [Nat.mul_self_lt_mul_self hk', Nat.mul_self_lt_mul_self hl',hupp k,hupp l]


set_option maxRecDepth 12000 in
private theorem middle_shell {a n : ℕ} (ha : 8≤a) (hb : a<14) :
    ∃ k l : ℕ, heptagonal k + heptagonal l ≡ n [MOD 2^a] ∧
      2*(heptagonal k+heptagonal l) < (2^a)^2 := by
  have size (x : ℕ) : 2*heptagonal x ≤ 5*x^2 := by
    unfold heptagonal
    have hh := Nat.mul_le_mul_left x (Nat.sub_le (5*x) 3)
    have hr : x*(5*x)=5*x^2 := by ring
    omega
  have hall : ∃ k l : ℕ, 4*k<2^a ∧ 4*l<2^a ∧ heptagonal k + heptagonal l ≡ n [MOD 2^a] := by
    interval_cases a
    · exact PolygonalFinite.short_by_mask heptagonal 64 256 4 (by decide) (by decide) (by decide +kernel) n
    · exact PolygonalFinite.short_by_mask heptagonal 128 512 4 (by decide) (by decide) (by decide +kernel) n
    · exact PolygonalFinite.short_by_mask heptagonal 256 1024 4 (by decide) (by decide) (by decide +kernel) n
    · exact PolygonalFinite.short_by_mask heptagonal 512 2048 4 (by decide) (by decide) (by decide +kernel) n
    · exact PolygonalFinite.short_by_mask heptagonal 1024 4096 4 (by decide) (by decide) (by decide +kernel) n
    · exact PolygonalFinite.short_by_mask heptagonal 2048 8192 4 (by decide) (by decide) (by decide +kernel) n
  obtain ⟨k,l,hk,hl,hr⟩ := hall
  exact ⟨k,l,hr,by nlinarith only [Nat.mul_self_lt_mul_self hk,Nat.mul_self_lt_mul_self hl, size k, size l]⟩

theorem all_positive (n : ℕ) (hn : 0<n) :
    ∃ p k l : ℕ, 0<p ∧ Nat.IsPractical p ∧ n=p+heptagonal k+heptagonal l := by
  by_cases hsmall : n ≤ 32768
  · exact PolygonalFinite.range_by_mask heptagonal 116 32768 (by decide +kernel) n hn hsmall
  obtain ⟨a,ha,hlo,hhi⟩ := dyadic_window 8 n (by norm_num; omega)
  obtain ⟨k,l,hcon,hsz⟩ := (lt_or_ge a 14).elim (middle_shell (n := n) ha) (high_shell (n := n))
  let M : ℕ := 2^a
  change M^2 < 2*n at hlo
  change n ≤ 2*M^2 at hhi
  change 2*(heptagonal k+heptagonal l)<M^2 at hsz
  have hlt : heptagonal k+heptagonal l<n := by omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcon
  change n - (heptagonal k+heptagonal l) = M*t at ht
  have heq : n = M*t + heptagonal k + heptagonal l := by omega
  have ht0 : 0<t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hp : 0<M := by dsimp [M]; positivity
  have hbound : t≤2*M := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [heq,hhi,Nat.zero_le (heptagonal k),Nat.zero_le (heptagonal l)]
  exact ⟨M*t,k,l,Nat.mul_pos hp ht0,A373687.practical_dyadic ht0 hbound,heq⟩

#print axioms all_positive
end PracticalHeptagonal
