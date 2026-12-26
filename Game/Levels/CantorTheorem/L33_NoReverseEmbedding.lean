import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 33
Title "逆向きの埋め込みと濃度の比較"

Introduction "
第11問で得た濃度の不等式を逆向きにすると、どのような埋め込みが必要ですか。

第32問は一つの写像に対する主張でした。ここでは、その向きの埋め込みが一つもないことを示します。
"

/-- 逆向きの埋め込みと濃度の比較。 -/
Statement (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  Hint "逆向きの不等式を仮定します。定義をたどると、埋め込みの存在が得られます。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{h} は `Nonempty` の証明です。中から埋め込みを一つ取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "埋め込み {e} が備えている単射性は、第32問で否定したものです。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNoReverseInj {e} {e}.injective`"
  exact TextII.cantorNoReverseInj e e.injective

NewTheorem TextII.cantorNoReverseInj TextII.cantorNoReverseEmbedding
DisabledTheorem TextII.cantorNoReverseEmbedding

Conclusion "
### 証明を振り返る
もし `TextII.SizeLE (Set α) α` なら、埋め込み `e : Set α ↪ α` を一つ取り出せます。すると `e.injective` が第32問に反します。第11問の向きには埋め込みがあり、逆向きにはありません。

第29〜32問では復号写像の分岐に排中律、原像を選ぶときに `Classical.choose` を使いました。次の課題では、どの原像も選ばずに同じ結論にたどり着けます。

### 紙で考える課題
`i : Set α → α` が単射だと仮定します。復号写像を作らずに

`D = {x | ∃ S : Set α, i S = x ∧ x ∉ S}`

と置き、`d = i D` とします。まず `d ∈ D` を仮定して矛盾を導き、`d ∉ D` を得てください。次に、この否定を使って `d ∈ D` の証人を一つ与えられますか。

どこで単射性を使いましたか。第29〜32問の方法と比べ、排中律も選択公理も要らない理由を説明しましょう。
"
