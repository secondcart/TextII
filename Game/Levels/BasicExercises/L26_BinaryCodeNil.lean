import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 26
Title "有限列の符号化：帰納法の基底段階"

Introduction "比較対象を任意にしておくことが帰納法で重要です。"

/-- 有限列の符号化：帰納法の基底段階。 -/
Statement : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  Hint "比較する任意の列と符号の等号を取ります。"
  intro r h
  Hint "比較する列が空かどうかを分けます。"
  rcases r with _ | ⟨b, r⟩
  Hint "空列同士なら等しいです。"
  rfl
  Hint "空でない列の符号は正です。"
  have hp := TextII.binaryCodeConsPos b r
  Hint "空列の符号を0に展開します。"
  change 0 = TextII.binaryCode (b :: r) at h
  Hint "正の符号と0は等しくなりません。"
  omega

NewTheorem TextII.binaryCodeConsEq

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
