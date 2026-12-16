import Game.Topics.Relations

World "Relations"
Level 16
Title "整数の整除関係：成立"

Introduction "
dvdRel a b は、ある整数 k が存在して b = a*k となることです。数学の a ∣ b と同じ意味です。
"

/-- 整数の整除関係：成立。 -/
Statement : TextII.dvdRel 2 6 := by
  Hint (strict := true) "整除の定義を存在命題に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.dvdRel`"
  unfold TextII.dvdRel
  Hint (strict := true) "6 = 2*3 なので証人 3 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint (strict := true) "残りの等式を計算で証明します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.dvdRel

Conclusion "
### 証明を振り返る
6 = 2 × 3 なので、整除の定義に現れる整数として 3 を選べます。割り切れることはこの商の存在で表されます。
"
