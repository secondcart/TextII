import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 25
Title "同じ符号なら先頭と残りの符号が一致"

Introduction "先頭が違う場合を排除し、先頭が同じ場合は残りの列の符号に帰着します。"

/-- 同じ符号なら先頭と残りの符号が一致。 -/
Statement (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  Hint "先頭の四通りを調べます。"
  cases b <;> cases c
  Hint "両方falseの再帰規則を展開します。"
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h
  Hint "先頭の等号と残りの符号の等号です。"
  exact ⟨rfl, by omega⟩
  Hint "falseとtrueの再帰規則を展開します。"
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h
  Hint "奇数と偶数なので矛盾します。"
  omega
  Hint "trueとfalseの再帰規則を展開します。"
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h
  Hint "偶数と奇数なので矛盾します。"
  omega
  Hint "両方trueの再帰規則を展開します。"
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h
  Hint "先頭の等号と残りの符号の等号です。"
  exact ⟨rfl, by omega⟩

NewTheorem TextII.binaryCodeConsPos

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
