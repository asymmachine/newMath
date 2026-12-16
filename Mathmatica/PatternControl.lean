import Std

/-! Finite trajectory certificates on a sparse, unbounded B3/S23 grid.
Generation zero is the seed. A pulse inserts a single live cell before updating.
Board comparisons ignore order. Transport checks one four-step displacement. -/
namespace PatternControl
abbrev Cell := Int × Int
abbrev Board := List Cell

def offsets : Board :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

def shift (v p : Cell) : Cell := (p.1 + v.1, p.2 + v.2)
def near (p : Cell) := offsets.map (shift p)

def next (s : Board) : Board :=
  (s.flatMap near).eraseDups.filter fun p =>
    let n := ((near p).filter (fun a => s.contains a)).length
    n == 3 || (n == 2 && s.contains p)

def same (a b : Board) : Bool :=
  a.all (fun p => b.contains p) && b.all (fun p => a.contains p)

def seed : Board :=
  [(-2,1),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,2),(1,2),(2,-1),(2,0),(2,2)]

def evolve (s : Board) : Nat → Board
  | 0 => s
  | n+1 => next (evolve s n)

def pulse (t : Nat) (p : Cell) : Board := p :: evolve seed t

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem vacant :
    ((evolve seed 1).contains (-1,1) || (evolve seed 1).contains (0,1) ||
      (evolve seed 3).contains (-1,0)) = false := by
  decide +kernel

theorem extinction : evolve seed 10 = [] := by decide +kernel

theorem fixed :
    let s := evolve (pulse 1 (-1,1)) 3
    (same s [(-1,-2),(-1,-1),(0,-2),(0,-1)] && same s (next s)) = true := by
  decide +kernel

theorem oscillator :
    let s := evolve (pulse 1 (0,1)) 2
    (s.length == 3 && !same s (next s) && same s (evolve s 2)) = true := by
  decide +kernel

theorem transport :
    let s := evolve (pulse 3 (-1,0)) 2
    (s.length == 5 && same (s.map (shift (1,-1))) (evolve s 4)) = true := by
  decide +kernel
end PatternControl
