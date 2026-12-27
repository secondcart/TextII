import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 10
Title "0、1、2 だけの集合は帰納的でない"

Introduction "
0、1、2 をそろえたところで止めると、第8問の帰納性のどちらの条件が破れますか。
"

/-- 0、1、2 だけの集合は帰納的でない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint "帰納性を仮定して、後者を取る規則を使えるようにします。"
  Hint (hidden := true) "入力例　`intro hI`"
  intro hI
  Hint (strict := true) "最後に列挙した 2 が入ることを `simp` で確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : TextII.twoOf {z} {s} ∈ (\{{z}, TextII.oneOf {z} {s}, TextII.twoOf {z} {s}} : Set {U}) := by simp`"
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by simp
  Hint (strict := true) "帰納性の第二成分を 2 に使い、後者の所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h3 : TextII.threeOf {z} {s} ∈ (\{{z}, TextII.oneOf {z} {s}, TextII.twoOf {z} {s}} : Set {U}) := {hI}.2 (TextII.twoOf {z} {s}) {h2}`"
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  Hint "第9問の非所属と、今得た 3 の所属を組み合わせましょう。"
  Hint (hidden := true) "入力例　`exact TextII.threeNotMember {E} {z} {s} {hz} {hs} {hNo} {h3}`"
  exact TextII.threeNotMember E z s hz hs hNo h3

NewTheorem TextII.firstThreeNotInductive
DisabledTheorem TextII.firstThreeNotInductive

Conclusion "
### 紙の証明
集合 `{0, 1, 2}` が帰納的だと仮定します。2 が入るので、その後者の 3 も入ります。これは第9問に反します。したがって、この集合は帰納的ではありません。
"
