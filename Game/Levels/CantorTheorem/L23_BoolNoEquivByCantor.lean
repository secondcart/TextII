import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 23
Title "Cantor の定理で Bool と冪集合の全単射を否定する"

Introduction "
第22問の単射を別の写像に取り替えれば、`Bool` と `Set Bool` を一対一に対応させられるでしょうか。

まず、部分集合の数を計算せずに答えを出しましょう。
"

/-- Cantor の定理で Bool と冪集合の全単射を否定する。 -/
Statement : ¬ Nonempty (Bool ≃ Set Bool) := by
  Hint "第12問の全単射の不存在を、型 `Bool` に適用します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNoEquiv Bool`"
  exact TextII.cantorNoEquiv Bool

Conclusion "
### 紙の証明
どの `f : Bool → Set Bool` にも、`f false` と `f true` のどちらとも違う対角集合があります。したがって `f` は全射になれません。全単射なら全射でもあるので、この二つの型の間には全単射が存在しません。
"
