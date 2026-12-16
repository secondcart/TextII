import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 38
Title "通常の自然数：後者の等号から元の等号"

Introduction "
後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

ここで示すのは `m = n` です。
"

/-- 通常の自然数：後者の等号から元の等号。 -/
Statement (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  Hint (strict := true) "第17回で証明した Nat.succ の単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.succInjective {h}`"
  exact TextII.succInjective h

Conclusion "
### 証明を振り返る
後続数同士が等しければ元の自然数も等しくなります。後続を一回取る操作は異なる数を区別し続けます。
"
