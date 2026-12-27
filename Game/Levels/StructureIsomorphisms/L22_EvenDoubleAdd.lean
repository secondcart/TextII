import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 22
Title "2 倍する写像は加法を保つ"

Introduction "
第5問で加法を保たなかった移動と、今回の 2 倍する写像では、和を先に取ったときにどんな違いが出ますか。
"

/-- 2 倍する写像は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenDouble := by
  Hint "加法の保存を確かめる二つの入力を取ります。"
  Hint (hidden := true) "入力例　`intro m n`"
  intro m n
  Hint "二つの偶数を整数として比べましょう。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "和の像と像の和を、どちらも整数の式で書きます。"
  Hint (hidden := true) "入力例　`change 2 * ({m} + {n}) = 2 * {m} + 2 * {n}`"
  change 2 * (m + n) = 2 * m + 2 * n
  Hint "分配法則で二つの式が一致します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.evenDoubleBijective

Conclusion "
### 証明を振り返る
`2(m + n) = 2m + 2n` が加法の保存を表します。第18問と同じ等式を、今度は写像の性質として読みました。
"
