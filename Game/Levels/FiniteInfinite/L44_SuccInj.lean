import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 44
Title "補充：自然数の後続写像は単射"

Introduction "
有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

無限集合で有限集合の性質が失敗する例を扱います。Nat.succ n は n+1 です。
"

/-- 補充：自然数の後続写像は単射。 -/
Statement : Function.Injective Nat.succ := by
  Hint (strict := true) "入力と出力の等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "後続の等号から元の自然数の等号を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
二つの後続数が等しければ、その直前の自然数も等しくなります。したがって一つずつ番号をずらす操作は単射です。
"
