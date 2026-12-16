import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 25
Title "同じ符号なら先頭と残りの符号が一致"

Introduction "先頭が違う場合を排除し、先頭が同じ場合は残りの列の符号に帰着します。"

/-- 同じ符号なら先頭と残りの符号が一致。 -/
Statement (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  Hint "先頭の四通りを調べます。"
  Hint (hidden := true) "入力例：`cases b <;> cases c`。変数名は画面に合わせてください。"
  cases b <;> cases c
  Hint "両方falseの再帰規則を展開します。"
  Hint (hidden := true) "入力例：`change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h`。変数名は画面に合わせてください。"
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h
  Hint "先頭の等号と残りの符号の等号です。"
  Hint (hidden := true) "入力例：`exact ⟨rfl, by omega⟩`。変数名は画面に合わせてください。"
  exact ⟨rfl, by omega⟩
  Hint "falseとtrueの再帰規則を展開します。"
  Hint (hidden := true) "入力例：`change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h`。変数名は画面に合わせてください。"
  change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h
  Hint "奇数と偶数なので矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "trueとfalseの再帰規則を展開します。"
  Hint (hidden := true) "入力例：`change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h`。変数名は画面に合わせてください。"
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h
  Hint "偶数と奇数なので矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "両方trueの再帰規則を展開します。"
  Hint (hidden := true) "入力例：`change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h`。変数名は画面に合わせてください。"
  change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h
  Hint "先頭の等号と残りの符号の等号です。"
  Hint (hidden := true) "入力例：`exact ⟨rfl, by omega⟩`。変数名は画面に合わせてください。"
  exact ⟨rfl, by omega⟩

NewTheorem TextII.binaryCodeConsPos

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 先頭の四通りを調べます。 Lean：`cases b <;> cases c`\n2. 定義上等しい具体的な式に読み替える。 両方falseの再帰規則を展開します。 Lean：`change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 1 at h`\n3. 得られた証明を現在の結論に適用する。 先頭の等号と残りの符号の等号です。 Lean：`exact ⟨rfl, by omega⟩`\n4. 定義上等しい具体的な式に読み替える。 falseとtrueの再帰規則を展開します。 Lean：`change 2 * TextII.binaryCode l + 1 = 2 * TextII.binaryCode r + 2 at h`\n5. 整数・自然数の線形算術を確認する。 奇数と偶数なので矛盾します。 Lean：`omega`\n6. 定義上等しい具体的な式に読み替える。 trueとfalseの再帰規則を展開します。 Lean：`change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 1 at h`\n7. 整数・自然数の線形算術を確認する。 偶数と奇数なので矛盾します。 Lean：`omega`\n8. 定義上等しい具体的な式に読み替える。 両方trueの再帰規則を展開します。 Lean：`change 2 * TextII.binaryCode l + 2 = 2 * TextII.binaryCode r + 2 at h`\n9. 得られた証明を現在の結論に適用する。 先頭の等号と残りの符号の等号です。 Lean：`exact ⟨rfl, by omega⟩`"
