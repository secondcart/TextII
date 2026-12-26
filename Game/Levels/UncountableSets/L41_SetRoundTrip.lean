import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 41
Title "集合を列に変換して復元する"

Introduction "
今度は任意の部分集合から出発します。列に直してから位置を集めると、元の集合が戻るでしょうか。

第40問では関数の等号でした。集合の等号なら、何を一つずつ比べればよいですか。
"

/-- 集合を列に変換して復元する。 -/
Statement (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  Hint "自然数を一つ固定して、復元した集合と元の集合で所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext n`"
  ext n
  Hint "所属を判定した真偽値が `true` であることと所属そのものは同値です。"
  Hint (hidden := true) "入力例　`simp [TextII.bitsToSet, TextII.setToBits]`"
  simp [TextII.bitsToSet, TextII.setToBits]

NewTheorem TextII.bitsRoundTrip

Conclusion "
### 証明を振り返る
列の第 n 成分が `true` になるのは、ちょうど n が元の集合に属するときです。復元した集合への所属条件が元と一致するので、集合の外延性から両者は等しくなります。
"
