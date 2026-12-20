module
public import Aurora.Core.ArenaDecoder.Fields
public import Aurora.Core.Syntax

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

namespace Wire

instance : Wire FIPGrade :=
  enum [.zero, .uniq, .lin, .linExact, .omega, .bot]
    (fun | .zero => 0 | .uniq => 1 | .lin => 2 | .linExact => 3 | .omega => 4 | .bot => 5)
    (by intro g; cases g <;> rfl)

instance : Wire SecrecyLabel :=
  enum [.pub, .hid] (fun | .pub => 0 | .hid => 1) (by intro s; cases s <;> rfl)

instance : Wire BvBinOp :=
  enum [.add, .sub, .mul, .bitXor, .bitAnd]
    (fun | .add => 0 | .sub => 1 | .mul => 2 | .bitXor => 3 | .bitAnd => 4)
    (by intro op; cases op <;> rfl)

instance : Wire AlgBinOp :=
  enum [.add, .sub, .mul] (fun | .add => 0 | .sub => 1 | .mul => 2)
    (by intro op; cases op <;> rfl)

instance : Wire CommitHolder :=
  enum [.localProver, .blindedTwoParty, .offlineDA]
    (fun | .localProver => 0 | .blindedTwoParty => 1 | .offlineDA => 2)
    (by intro h; cases h <;> rfl)

instance : Wire ByteWidth :=
  enum [.b1, .b2, .b4, .b8] (fun | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)
    (by intro w; cases w <;> rfl)

end Wire
end Aurora.Core.ArenaDecoder
end
