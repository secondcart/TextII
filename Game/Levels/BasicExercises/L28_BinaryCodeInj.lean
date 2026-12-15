import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 28
Title "有限列の符号化は単射"

Introduction "ゲームでは List.rec で帰納原理を使います。通常の induction を使った別解も補助教材に収録します。"

/-- 有限列の符号化は単射。 -/
Statement : Function.Injective TextII.binaryCode := by
  Hint "二つのリストと符号の等号を取ります。"
  intro l r h
  Hint "基底段階と帰納段階をリストの帰納原理で組み合わせます。"
  exact List.rec (motive := fun l => ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) TextII.binaryCodeNil TextII.binaryCodeStep l r h

NewTheorem TextII.binaryCodeStep

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
