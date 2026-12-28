import Dec27GEOrbitBranch
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Prime.Lemmas

/-! A global lift in the unbounded orbit cannot use a prime power for the shift. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {a n p u v x y Z : ℤ}

theorem split_required (ha : 4≤a) (hv : a≤v) (hp : v^2≤ |p|)
    (hn : |n|< |p|^3) (sg : u*p<0) (cp : IsCoprime u p)
    (h : n=u*v+(a^3+1)*p^3)
    (row : n=u^3+(a^3+1)*p^3-3*u*p*Z)
    (xy : x+y=p) (lev : (u+a*p)^3+x^3+y^3=n) :
    ¬IsPrimePow |u| := by
  have nu : u≠0 := by rintro rfl; simp at sg
  have np : p≠0 := by rintro rfl; simp at sg
  have hd : 3*p ∣ u^2-v := by
    refine ⟨Z,?_⟩
    apply mul_left_cancel₀ nu
    linear_combination h-row
  have prod : u ∣ x*y := by
    refine ⟨a*u+a^2*p+Z,?_⟩
    apply mul_left_cancel₀ (show 3*p≠0 by omega)
    linear_combination -lev-row+(x^2-x*y+y^2+p*(x+y)+p^2)*xy
  have non : ∀ x y : ℤ, x+y=p → (u+a*p)^3+x^3+y^3=n → ¬u ∣ x := by
    rintro x y hx hl ⟨k,hk⟩
    have h₁ := branch ha hv hp hn sg h hd hx hl (by decide : (1:ℤ)≠0)
      (show x*1=u*k by simpa using hk)
    norm_num at h₁
    nlinarith only [ha,hv,hp,h₁,sq_nonneg (v-2)]
  rintro ⟨r,k,hr,hk,he⟩
  have dr : r∣u := (dvd_abs _ _).mp (he ▸ dvd_pow_self r hk.ne')
  have dv : r^k∣x*y := by rw [he]; exact (abs_dvd _ _).mpr prod
  by_cases dx : r∣x
  · have dy : ¬r∣y := by
      intro dy
      exact hr.not_isUnit (cp.isUnit_of_dvd' dr (xy ▸ dvd_add dx dy))
    have r1 := hr.pow_dvd_of_dvd_mul_right k dy dv
    rw [he,abs_dvd] at r1
    exact non x y xy lev r1
  · have r1 := hr.pow_dvd_of_dvd_mul_left k dx dv
    rw [he,abs_dvd] at r1
    exact non y x (by rw [add_comm,xy]) (by linear_combination lev) r1

variable {H e : ℤ} {K L : ℕ} {r : State ℤ}

theorem Anchored.split_required (hn : 1<n)
    (h : Anchored n (a^3+1) e H p u r K L) (ha : 4≤a)
    (hh : n^2≤H) (ah : a+2≤H)
    (row : n=u^3+(a^3+1)*p^3-3*u*p*Z)
    (xy : x+y=p) (lev : (u+a*p)^3+x^3+y^3=n) :
    ¬IsPrimePow |u| := by
  have hb : 2≤a^3+1 := by
    have a3 := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) ha 3
    omega
  obtain ⟨_,_,sg,pn,_⟩ := grow hn h hb hh ah
  have lx := h.tall
  have hx : |r.x|^2≤ |p| := by
    have yp : r.y*p= |r.x|^3-n^2 := by
      rw [abs_of_neg h.neg]
      linear_combination -h.pair.first
    by_contra! lt
    have t := mul_le_mul h.order (show |p|≤ |r.x|^2-1 by omega)
      (abs_nonneg p) (abs_nonneg r.x)
    rw [←abs_mul] at t
    nlinarith only [t,yp,le_abs_self (r.y*p),hh,lx]
  apply Orbit.split_required ha (show a≤ |r.x| by omega) hx pn sg h.pair.cop _ row xy lev
  rw [abs_of_neg h.neg]
  linear_combination -h.pair.second

#print axioms split_required
#print axioms Anchored.split_required

end ThreeCubesResearch.GURec.State.Shift.Orbit
