import Quantum.Spin.Figure.Interpolation

open Quantum.Spin.Plot

def decimal (s : String) : IO ℚ := do
  let [a,b] := s.splitOn "." | throw (IO.userError s!"Invalid decimal {s}")
  let some i := a.toNat? | throw (IO.userError s!"Invalid decimal {s}")
  let some j := b.toNat? | throw (IO.userError s!"Invalid decimal {s}")
  return (i:ℚ) + (j:ℚ) / 10^b.length

def main : IO Unit := do
  let raw ← IO.FS.readFile "paper/frontier.csv"
  let "backup,error" :: rows := raw.trimAscii.toString.splitOn "\n"
    | throw (IO.userError "Missing header")
  let points := samples.map (fun w => (w.d,w.e)) ++ [(w78.nextD,w78.nextE)]
  unless rows.length == 80 && rows.length == points.length do
    throw (IO.userError "Unexpected number of plotted points")
  for row in rows, (d,e) in points do
    let [x,y] := row.splitOn "," | throw (IO.userError s!"Invalid pair {row}")
    unless (← decimal x) == 50*(1+d) && (← decimal y) == 100*e do
      throw (IO.userError s!"Figure 2 certificate mismatch at {row}")
  IO.println "PASS. All 80 Figure 2 coordinates agree exactly with the Lean witnesses."
