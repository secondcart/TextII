import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 27
Title "有限列の符号化：帰納段階"

Introduction "帰納法の仮定は任意の比較対象 r に使える形です。二つの列の残りが一致することを示します。"

/-- 有限列の符号化：帰納段階。 -/
Statement (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  Hint "任意の比較対象と符号の等号を取ります。"
  intro r h
  Hint "比較対象が空かどうかを分けます。"
  rcases r with _ | ⟨c, r⟩
  Hint "空でない列の符号が正であることを使います。"
  have hp := TextII.binaryCodeConsPos b l
  Hint "右側の空列の符号を0にします。"
  change TextII.binaryCode (b :: l) = 0 at h
  Hint "矛盾します。"
  omega
  Hint "先頭と残りの符号が等しいことを取り出します。"
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  Hint "残りの列について帰納法の仮定を適用します。"
  have hl := ih r ht
  Hint "先頭と残りが一致するので列が等しいです。"
  rw [hbc, hl]

NewTheorem TextII.binaryCodeNil

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
