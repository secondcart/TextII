import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 21
Title "例16.5：法2の商型の等号"

Introduction "法4で同値な代表元の出力は法2で等しくなります。"

/-- 例16.5：法2の商型の等号。 -/
Statement (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  Hint "同値性から商型の等号を得る Quotient.sound を適用します。"
  apply Quotient.sound
  Hint "法2の合同関係を目標にします。"
  change TextII.modRel 2 a b
  Hint "前問の定理に法4の合同を渡します。"
  exact TextII.mod4To2Rel a b h

NewTheorem TextII.mod4To2Rel

Conclusion "指定された対応が代表元によらないことを証明しました。"
