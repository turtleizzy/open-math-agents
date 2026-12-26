import Dec26GCIntersect
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NormNum

/-! Lift a simple zero of a quadratic from the reduced quotient modulo
a principal ideal to any prescribed power of that ideal. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R]

theorem nil_lift {s c x : R} (h0 : IsNilpotent (f s c x)) (hd : IsUnit (2*x-s)) :
    ∃ y : R, f s c y = 0 := by
  obtain ⟨n,hn⟩ := h0
  have hv : f s c x^(n+1)=0 := by rw [pow_succ,hn,zero_mul]
  clear hn
  induction n generalizing x with
  | zero => exact ⟨x,by simpa using hv⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := hd.exists_right_inv
    let y := x-f s c x*v
    have hy : f s c y=(f s c x)^2*v^2 := by
      unfold y f
      linear_combination -(x^2-s*x+c)*e
    have hy' : IsNilpotent (-2*v*f s c x) :=
      ⟨n+1+1,by rw [mul_pow,hv,mul_zero]⟩
    apply ih (x:=y)
    · rw [show 2*y-s= -2*v*f s c x+(2*x-s) by unfold y; ring]
      exact hy'.isUnit_add_right_of_commute hd (Commute.all _ _)
    · rw [hy,mul_pow,← pow_mul,show 2*(n+1)=n+1+1+n by omega,pow_add,hv,zero_mul,zero_mul]

abbrev ModRed (p : R) := R ⧸ (Ideal.span {p}).radical

def red (p : R) : R →+* ModRed p := Ideal.Quotient.mk _

theorem reduced (p : R) : IsReduced (ModRed p) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

theorem red_self (p : R) : red p p=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_refl _)))

private theorem nil_mod {p a : R} (e : ℕ) (h : red p a=0) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {p^e}) a) := by
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨n*e,?_⟩
  rw [← map_pow,pow_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp hn) _

theorem lift_power {p s c x v : R} (e : ℕ)
    (h : f (red p s) (red p c) (red p x)=0)
    (hv : (2*red p x-red p s)*red p v = 1) :
    ∃ y : R, p^e ∣ f s c y := by
  let m := Ideal.Quotient.mk (Ideal.span {p^e})
  have h0 : IsNilpotent (f (m s) (m c) (m x)) := by
    have ht := nil_mod (p:=p) (a:=f s c x) e (by simpa [f] using h)
    simpa [m,f] using ht
  have hd : IsUnit (2*m x-m s) := by
    have hn := nil_mod (p:=p) (a:=(2*x-s)*v-1) e
      (by simp [map_ofNat,hv])
    have ha := hn.isUnit_add_one
    apply isUnit_of_mul_isUnit_left (y:=m v)
    simpa [map_ofNat,m] using ha
  obtain ⟨b,hb⟩ := nil_lift h0 hd
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨y,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  simpa [m,f] using hb

end ThreeCubesResearch.Fixed
