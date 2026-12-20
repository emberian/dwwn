module
public import Aurora.Core.ArenaDecoder.Wire

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

instance : Wire CapVal :=
  Wire.via (fun c => (c.nodeId, c.bankId, c.rightsBits, c.guardBits, c.guardLen))
    (fun (n,b,r,g,w) => ⟨n,b,r,g,w⟩) (fun _ => rfl)

instance : Wire CamHandle :=
  Wire.via CamHandle.raw CamHandle.mk (fun _ => rfl)

/-- Reuse the same scalar field encodings as the signature's CSR storage. -/
instance : Wire stdAlgSig.Regime := (stdAlgSig.storage.get rfl).1

instance carrierWire (r : stdAlgSig.Regime) : Wire (stdAlgSig.Carrier r) :=
  (stdAlgSig.storage.get rfl).2 r

end Aurora.Core.ArenaDecoder
end
