import Game.Topics.BasicExercises

open Set
namespace TextII

-- 通常のLeanでは induction を用いて同じ帰納段階を組み合わせられる。
example : Function.Injective binaryCode := by
  intro l r h
  induction l generalizing r with
  | nil => exact binaryCodeNil r h
  | cons b l ih => exact binaryCodeStep b l ih r h

-- 長さ0の列は一つ。長さを記録する型は依存和型。
example : BinaryWords := ⟨0, fun i => Fin.elim0 i⟩
#eval binaryCode []
#eval binaryCode [false]
#eval binaryCode [true]
#eval binaryCode [false, true]
#eval binaryCode [true, false]

-- 論理的な翻訳と、翻訳した命題の証明を区別する。
#check reviewRationalSquareLogical
#check parityBijective
#check negAddEquiv
#print axioms binaryCodeInj
#print axioms binaryWordsCountable
#print axioms russellImpossible

end TextII
