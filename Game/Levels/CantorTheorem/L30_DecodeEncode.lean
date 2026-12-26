import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 30
Title "単射で符号化した集合を復元する"

Introduction "
第29問とは違い、今度は実際に使われる符号 `i S` を復号します。復号写像が選んだ原像と、最初の `S` が同じだと分かるのはなぜでしょうか。

原像の存在を示す段階と、その原像がただ一つに決まる段階を分けて考えます。
"

/-- 単射で符号化した集合を復元する。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  Hint (strict := true) "符号 {i} {S} に原像があることを、等式がそのまま成り立つ候補で証明できますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hex : ∃ T : Set {α}, {i} T = {i} {S} := ⟨{S}, rfl⟩`"
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  Hint "原像の存在が分かったので、復号写像の条件分岐を見てみましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.cantorDecode`"
  unfold TextII.cantorDecode
  Hint "{hex} を使い、条件が成り立つ側の値に書き換えます。"
  Hint (hidden := true) "入力例　`rw [dite_eq_left {hex}]`"
  rw [dite_eq_left hex]
  Hint "選ばれた集合と元の集合を比べます。単射性 {hi} によれば、どの二つの符号が等しければ十分ですか。"
  Hint (hidden := true) "入力例　`apply {hi}`"
  apply hi
  Hint "選んだ原像の符号について、`Classical.choose_spec` が保証する等式を使います。"
  Hint (hidden := true) "入力例　`exact Classical.choose_spec {hex}`"
  exact Classical.choose_spec hex

NewTheorem TextII.cantorDecodeOutside

Conclusion "
### 証明を振り返る
`S` 自身が `i S` の原像です。復号写像は存在の証明 `hex` から `Classical.choose hex` で一つ選び、`Classical.choose_spec hex` がその符号は `i S` だと保証します。ここで `i` の単射性を使うと、選んだ集合は `S` に一致します。

Lean のこの定義は原像の取り出しに古典的選択を使います。単射性が保証するのは、どの原像を選んでも結果が同じだということです。
"
