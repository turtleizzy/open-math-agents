import Dec29StrideClamp
import Dec29StrideScaled

/-! Three consecutive changes of active direction are coplanar, regardless of gaps. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {n : ℤ} {J i j k : ℕ}

theorem Ready.bridge (w : Ready s n J) (hi : J≤ i/1000000)
    (lt : i< j) (near : j≤8*i) (jk : j< k) (diff : cross (s.step i) (s.step j)≠0)
    (par : ∀ t, j≤ t → t< k → cross (s.step t) (s.step j)=0) :
    det (s.step i) (s.step j) (s.step k)=0 := by
  have large := w.large
  have hh : J≤ i := by omega
  by_cases short : k ≤ 65536*i
  · exact w.local_det hh le_rfl lt.le (by omega) (by omega) (by omega) (by omega)
  let L := i/1000000
  have lj : L≤ j := by unfold L;omega
  have hiL : i≤100000000*L := by unfold L;omega
  have hjL : j≤100000000*L := by unfold L;omega
  have hL : J≤ L := hi
  obtain ⟨u,du⟩ := exists_coord diff
  have e := s.coordinates (a:=s.step i) L lj jk.le
    (fun t l g => w.local_det hL (by unfold L;omega) lj l hiL hjL (by omega)) par u
  have wi : Width L (s.step i) := (w.short i hh).mono (by unfold L;omega)
  have wj : Width L (s.step j) := (w.short j (by omega)).mono (by unfold L;omega)
  have t := w.parallel (by omega : J ≤ j) jk (cross_ne_right diff) par
  have a : Deep (k/16/6) (polar (s.step i) (s.T k)) := by
    refine scaled (L:=L) (r:=i) (m:=k/16) (by unfold L;omega) (by omega) (by omega)
      (((wi.cross wj) u).mono (by omega)) du (w.size L hL) wi wj
      ((w.nt L hL).mono (by omega)) ?_ e (w.miss k (by omega))
      ((w.value k (by omega)).down (by omega)) t (w.tangent i hh k (by omega))
    exact ((((w.size j (by omega)).sub (w.size L hL)).cross wj) u).mono (by unfold L;omega)
  exact det_criterion (n:=k/10000) (r:=k/16/6)
    (wi.mono (by unfold L;omega)) (wj.mono (by unfold L;omega))
    ((w.short _ (by omega)).mono (by omega)) (w.nt k (by omega)) w.level
    (by omega) ((w.value k (by omega)).down (by omega)) a (t.down (by omega))
    ((w.tangent k (by omega) k le_rfl).down (by omega))

#print axioms Ready.bridge

end ThreeCubesResearch.Stride
