import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 34
Title "後者が等しく元が異なるときの所属"

Introduction "
`s x = s y` なのに `x ≠ y` だと仮定します。`x` が `s y` に入る理由として、何が残るでしょうか。
"

/-- 後者が等しく元が異なるときの所属。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  Hint (strict := true) "まず `{x}` と自分の後者との関係を第1問から得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {E} {x} ({s} {x}) := TextII.selfMemSucc {E} {s} {hs} {x}`"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint "二つの後者の等式で、所属先だけを書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "`{s} {y}` に入る二つの理由を `{hs}` で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hs} {y} {x}).mp {hx} with hm | heq`"
  rcases (hs y x).mp hx with hm | heq
  Hint "もとの元の場合は必要な所属がすでに得られています。"
  Hint (hidden := true) "入力例　`exact {hm}`"
  exact hm
  Hint "等しい場合は `{hne}` と矛盾します。"
  Hint (hidden := true) "入力例　`exact False.elim ({hne} {heq})`"
  exact False.elim (hne heq)

NewTheorem TextII.succEqualMem
DisabledTheorem TextII.succEqualMem

Conclusion "
### 紙の証明
第1問より `x` は `s x` に入ります。後者が等しいので `x` は `s y` にも入ります。後者の所属条件から `E x y` または `x = y` ですが、等しい場合は仮定に反します。よって `E x y` が成り立ちます。
"
