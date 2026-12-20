import Game.Topics.Relations

World "Relations"
Level 16
Title "整数の整除関係：成立"

Introduction "
`TextII.dvdRel a b` は、`b = a * k` を満たす整数 k が存在するという意味です。数学の `a ∣ b` に当たります。どちらが割る数で、どちらが割られる数でしょうか。
"

/-- 整数の整除関係：成立。 -/
Statement : TextII.dvdRel 2 6 := by
  Hint "整除の定義を存在命題に展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.dvdRel`"
  unfold TextII.dvdRel
  Hint "6 は 2 の何倍ですか。その整数を証人にして、等式を残しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint "残りの等式を計算で証明します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.dvdRel

Conclusion "
### 証明を振り返る
6 = 2 × 3 なので、整除の定義に現れる整数として 3 を選べます。割り切れることはこの商の存在で表されます。
"
