import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 31
Title "復元の等式から復号写像の全射性を得る"

Introduction "
第30問では、ある集合を符号化してから復号すると元に戻りました。任意の部分集合を復号結果として得るには、何を入力すればよいでしょうか。

第14回で調べた、片側の逆写像と全射性の関係を思い出しましょう。
"

/-- 復元の等式から復号写像の全射性を得る。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  Hint "復号結果として得たい部分集合を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro S`"
  intro S
  Hint "第30問で {S} に戻ったとき、復号写像に何を渡しましたか。その入力と復元の等式を組にしましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{i} {S}, TextII.cantorDecodeEncode {i} {hi} {S}⟩`"
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

NewTheorem TextII.cantorDecodeEncode

Conclusion "
### 証明を振り返る
どんな `S` に対しても、符号 `i S` を復号すれば `S` が得られます。復号写像にとって `i` は右逆写像なので、復号写像は全射です。ここでは第30問で得た等式をそのまま使えます。
"
