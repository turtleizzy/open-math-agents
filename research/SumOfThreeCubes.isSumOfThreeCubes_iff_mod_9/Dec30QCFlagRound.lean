import Dec30QCFlagTest
import Dec26GridHeight

/-! Rounding in a prescribed residue class of the evaluation lattice, with a bound on the resulting twist. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open NormGrid

theorem round_int (x m : ℤ) (h : 0 < m) :
    ∃ t : ℤ, |x-3*m*t| ≤ 2*m := by
  let a := x+m
  have hm : 0 < 3*m := by omega
  have lo := Int.emod_nonneg a hm.ne'
  have hi := Int.emod_lt_of_pos a hm
  have eq := Int.emod_add_mul_ediv a (3*m)
  refine ⟨a/(3*m),?_⟩
  rw [abs_le]
  unfold a at *
  omega

theorem round_eis (x : Eis) (m : ℤ) (h : 0 < m) :
    ∃ t : Eis, size (x-3*(m:Eis)*t) ≤ 2*m := by
  obtain ⟨r,hr⟩ := round_int x.re m h
  obtain ⟨s,hs⟩ := round_int x.im m h
  refine ⟨⟨r,s⟩,?_⟩
  rw [show (3:Eis)*m= ((3*m:ℤ):Eis) by push_cast; rfl]
  simpa [size,re_mul,im_mul] using And.intro hr hs

def minus {R : Type*} [CommRing R] (U : Vec R) (k : R) (V : Vec R) : Vec R :=
  ⟨U.r-k*V.r,U.s-k*V.s,U.t-k*V.t⟩

theorem round_box {m s : ℤ} (U : Vec Eis) (hm : 0 < m) (hs : 1 ≤ s) :
    ∃ V : Vec Eis, Small (minus U (3*(m:Eis)) V) s (2*s*m) := by
  obtain ⟨r,hr⟩ := round_eis U.r m hm
  obtain ⟨a,ha⟩ := round_eis U.s m hm
  obtain ⟨b,hb⟩ := round_eis U.t m hm
  have lo : 2*m ≤ 2*s*m := by nlinarith
  refine ⟨⟨r,a,b⟩,hr.trans ?_,ha.trans lo,?_⟩
  · exact lo.trans (le_mul_of_one_le_left (by omega) (by omega))
  · change s*size (U.t-3*m*b) ≤ 2*s*m
    exact (mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ s)).trans (by ring_nf; exact le_rfl)

theorem bounded_rescale {n s m : ℤ} {q q₀ : Eis} {V : Vec Eis}
    (hm : 0 < m) (hs : 1 ≤ s) (hn : |n| ≤ s^3) (hu : s^3 ≤ 8*|n|)
    (hb : q₀.norm ≤ twistBound n)
    (hv : Small V s (2*s*m)) (eq : (m:Eis)^3*q=q₀*N (n:Eis) V) :
    q.norm ≤ qBound n := by
  have hV : (N (n:Eis) V).norm ≤ 6 * 72^3 * (8*|n|)^4 * m^6 := by
    rw [←norm_R]
    calc
      _ ≤ |N n (R n V)| := le_abs_self _
      _ ≤ 6*(18*s^2*(2*s*m)^2)^3 := (R_box hs hn (by positivity) hv).bound hs hn
      _ = 6 * 72^3 * (s^3)^4 * m^6 := by ring
      _ ≤ _ := by gcongr
  have hc := congrArg (fun z : Eis => z.norm) eq
  simp only [map_mul,map_pow,norm_intCast,Int.cast_id] at hc
  apply le_of_mul_le_mul_right _ (show 0 < m^6 by positivity)
  calc
    _ = q₀.norm * (N (n:Eis) V).norm := by linear_combination hc
    _ ≤ twistBound n*(6 * 72^3 * (8*|n|)^4*m^6) :=
      mul_le_mul hb hV (norm_nonneg _) (by unfold twistBound; positivity)
    _ = qBound n * m^6 := by unfold qBound twistBound; ring

#print axioms round_box
#print axioms bounded_rescale

end Flag

end ThreeCubesResearch.QC
