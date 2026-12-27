import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 1
Title "集合自身は後者に属する"

Introduction "
第23回第21問で調べた後者 `s x = x ∪ {x}` には、`x` 自身が入ります。所属条件のどちらの側を使えば分かりますか。

`E y x` を「`y` は `x` に属する」と読みます。`TextII.SuccessorSpec` をすべての `x` に要求したものが `TextII.SuccMapSpec E s` です。`hs x y` は `E y (s x) ↔ E y x ∨ y = x` を表します。
"

/-- 集合自身は後者に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  Hint "`{hs} {x} {x}` のどちらの向きが、後者への所属を結論に持ちますか。"
  Hint (hidden := true) "入力例　`apply ({hs} {x} {x}).mpr`"
  apply (hs x x).mpr
  Hint "もとの元であることは仮定していません。選言のうち等号の側を選びましょう。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "同じ対象を左右で比べています。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.SuccMapSpec
NewTheorem TextII.selfMemSucc
DisabledTheorem TextII.selfMemSucc

Conclusion "
### 証明を振り返る
`x` が空でも `x = x` は成り立ちます。後者に新しく加えるのは、この `x` 自身です。
"
