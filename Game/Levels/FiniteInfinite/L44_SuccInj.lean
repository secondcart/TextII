import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 44
Title "自然数の後続写像は単射"

Introduction "
第43問の `Fin n` から自然数全体に移ります。後続写像 `Nat.succ n = n + 1` で、二つの入力が同じ出力になることはありますか。
"

/-- 自然数の後続写像は単射。 -/
Statement : Function.Injective Nat.succ := by
  Hint "入力と出力の等号を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "後続の等号から元の自然数の等号を導きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
二つの後続数が等しければ、その直前の自然数も等しくなります。したがって一つずつ番号をずらす操作は単射です。
"
