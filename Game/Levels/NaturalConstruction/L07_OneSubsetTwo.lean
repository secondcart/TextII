import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 7
Title "1 は 2 の部分集合"

Introduction "
第6問の `1 ∈ 2` を `1 ⊆ 2` に替えます。今度は 1 自身と 1 の元のどちらに注目しますか。

`TextII.ObjectSubset E A B` は `∀ x, E x A → E x B` のことです。
"

/-- 1 は 2 の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint "包含の定義に従い、対象と、それが 1 に入るという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "第2問の定理で、`{x}` の所属先を 1 からその後者へ移してください。"
  Hint (hidden := true) "入力例　`exact TextII.memSuccOfMem {E} {s} {hs} (TextII.oneOf {z} {s}) {x} {hx}`"
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

NewTheorem TextII.oneSubsetTwo
DisabledTheorem TextII.oneSubsetTwo

Conclusion "
### 紙の証明
1 の元を任意に一つ取ります。第2問により、その元は 1 の後者にも属します。1 の後者は 2 ですから、1 は 2 の部分集合です。

### 紙で考える課題
0、1、2、3 を、数字を使わずに `∅` と波括弧で書いてください。`m, n` がこの四つを動くとき、`m ∈ n` と `m ⊆ n` の真偽を表にしましょう。`m ∈ n` と `m < n` はいつ一致しますか。所属から包含が従うことも確かめてください。
"
