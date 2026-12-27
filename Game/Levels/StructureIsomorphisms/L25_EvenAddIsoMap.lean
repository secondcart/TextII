import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 25
Title "加法同型から和の等式を取り出す"

Introduction "
第21問の全単射と第22問の等式を組にすると、どのように使えるでしょうか。

`AddEquiv` は加法を保つ全単射をまとめた型で、`α ≃+ β` と書きます。`TextII.evenAddEquiv` はその一例です。
"

/-- 加法同型から和の等式を取り出す。 -/
Statement (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  Hint "加法同型が持つ `.map_add` に二つの入力を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.evenAddEquiv.map_add {m} {n}`"
  exact TextII.evenAddEquiv.map_add m n

NewDefinition TextII.evenAddEquiv AddEquiv
NewTheorem TextII.evenInverseAdd

Conclusion "
### 証明を振り返る
加法同型から、和を写す等式をそのまま取り出せます。逆向きの加法同型にも `.map_add` を使えます。
"
