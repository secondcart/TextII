import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 26
Title "有限列の符号化：帰納法の基底段階"

Introduction "
左の列について帰納法を行います。左が空列のとき、符号が等しい右の列 `r` には何が残るでしょうか。帰納法で示す性質に `∀ r` を含めておきます。
"

/-- 有限列の符号化：帰納法の基底段階。 -/
Statement : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  Hint "比較相手と、空列と同じ符号を持つという仮定を取ります。"
  Hint (hidden := true) "入力例　`intro r h`"
  intro r h
  Hint "比較相手に先頭があるかどうかで分けます。"
  Hint (hidden := true) "入力例　`rcases {r} with _ | ⟨b, {r}⟩`"
  rcases r with _ | ⟨b, r⟩
  Hint "空列どうしなら、すでに両辺が一致しています。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "先頭がある枝では第24問から符号の正値性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.binaryCodeConsPos {b} {r}`"
  have hp := TextII.binaryCodeConsPos b r
  Hint "仮定の左辺に空列の計算規則を使います。"
  Hint (hidden := true) "入力例　`change 0 = TextII.binaryCode ({b} :: {r}) at {h}`"
  change 0 = TextII.binaryCode (b :: r) at h
  Hint "正の自然数が 0 に等しいという矛盾を示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.binaryCodeConsEq

Conclusion "
### 証明を振り返る
比較相手が空列なら結論は明らかです。先頭があるなら、第24問によりその符号は正で、空列の符号 0 とは一致しません。これで任意の `r` に対する基底段階を示しました。
"
