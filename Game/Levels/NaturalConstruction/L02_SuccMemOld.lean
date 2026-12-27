import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 2
Title "もとの元は後者にも属する"

Introduction "
第1問で `x` 自身を加えたとき、もともと `x` に入っていた `y` はどうなりますか。
"

/-- もとの元は後者にも属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  Hint "`{hs} {x} {y}` を使って、後者に入る二つの理由を表示しましょう。"
  Hint (hidden := true) "入力例　`apply ({hs} {x} {y}).mpr`"
  apply (hs x y).mpr
  Hint "仮定 `{hy}` は選言のどちらに当たりますか。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "もとの所属を表す仮定をそのまま渡せます。"
  Hint (hidden := true) "入力例　`exact {hy}`"
  exact hy

NewTheorem TextII.memSuccOfMem
DisabledTheorem TextII.memSuccOfMem

Conclusion "
### 証明を振り返る
`y` がもとの元だと分かれば、それだけで後者に入ります。後者を取る操作は、すでにある元を残します。
"
