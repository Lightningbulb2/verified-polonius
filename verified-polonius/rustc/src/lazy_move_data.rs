use std::cell::OnceCell;
use std::ops::Deref;

use rustc_middle::mir::Body;
use rustc_middle::ty::TyCtxt;
use rustc_mir_dataflow::move_paths::MoveData;

/// The move data of a body, which is made when it is used for the first time. Most bodies are
/// checked without it.
pub(crate) struct LazyMoveData<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    data: OnceCell<MoveData<'tcx>>,
}

impl<'a, 'tcx> LazyMoveData<'a, 'tcx> {
    /// `data` must be empty or belong to `body`.
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        body: &'a Body<'tcx>,
        data: OnceCell<MoveData<'tcx>>,
    ) -> Self {
        LazyMoveData { tcx, body, data }
    }

    pub(crate) fn into_data(self) -> OnceCell<MoveData<'tcx>> {
        self.data
    }
}

impl<'tcx> Deref for LazyMoveData<'_, 'tcx> {
    type Target = MoveData<'tcx>;

    fn deref(&self) -> &MoveData<'tcx> {
        self.data.get_or_init(|| MoveData::gather_moves(self.body, self.tcx, |_| true))
    }
}
